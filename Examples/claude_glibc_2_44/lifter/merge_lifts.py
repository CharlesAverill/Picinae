"""Merge single-function lifts into one multi-function program (as the 2.35 lifts of
seed48 did: seed48 + seed48_r in one seed48_amd64).

  python lifter/merge_lifts.py <into>_amd64.v <other>_amd64.v ...

Appends the match arms of each other lift (global addresses, so they cannot clash)
before the final `| _ => None` of the first one, marks each block with a
`(* ---- name ---- *)` comment, and adds a `function:` line per merged lift to the
header.  The IL text is copied unchanged.  The other files are left in place.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent


def arms(text):
    i = text.index("match a with\n") + len("match a with\n")
    j = text.index("\n| _ => None\nend.")
    return text[i:j].strip("\n")


def main():
    into, others = HERE / sys.argv[1], [HERE / a for a in sys.argv[2:]]
    s = into.read_text(encoding="utf-8")
    first = re.search(r"^function: (\S+)$", s, re.M)
    if "(* ---- %s ---- *)" % first.group(1) not in s:
        s = s.replace("match a with\n", "match a with\n\n(* ---- %s ---- *)\n" % first.group(1), 1)
    for o in others:
        t = o.read_text(encoding="utf-8")
        name = re.search(r"^function: (\S+)$", t, re.M).group(1)
        if "(* ---- %s ---- *)" % name in s:
            continue
        k = s.index("\n| _ => None\nend.")
        s = s[:k] + "\n\n(* ---- %s ---- *)\n" % name + arms(t) + "\n" + s[k:]
        h = [m.end() for m in re.finditer(r"^function: \S+$", s, re.M)][-1]
        s = s[:h] + "\nfunction: %s" % name + s[h:]
    into.write_text(s, encoding="utf-8")
    print("merged", [o.name for o in others], "into", into.name)


if __name__ == "__main__":
    main()
