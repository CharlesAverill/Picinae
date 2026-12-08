import re,sys,pathlib
D=pathlib.Path(sys.argv[1])
ops=set()
files=["ia.sinc","avx.sinc","avx2.sinc","avx_manual.sinc","avx2_manual.sinc","macros.sinc"]
for f in files+["avx512.sinc","avx512_manual.sinc"]:
    for m in re.finditer(r'define\s+pcodeop\s+(\w+)',(D/f).read_text()): ops.add(m.group(1))
FAM=re.compile(r'^(V?P(AND|ANDN|OR|XOR)|V?PCMPEQ[BWDQ]|V?PM(IN|AX)[SU][BWD]|MOVBE|V?MOVNT(DQ|PD|PS|DQA|I|Q)|V?PS(LL|RL|RA)[WDQ]|V?PS(LL|RL)DQ|V?PSHUF(D|HW|LW|W))$')
def ctors(text):
    lines=text.split('\n'); i=0
    while i<len(lines):
        l=lines[i]
        if l.startswith(':'):
            start=i; buf=l
            j=i
            while '{' not in buf.split('#')[0] and j+1<len(lines): j+=1; buf+='\n'+lines[j]
            depth=0; k=buf.index('{'); body=''
            # collect until braces balance
            rest=buf[k:]; j2=j
            while True:
                depth=rest.count('{')-rest.count('}')
                if depth<=0: break
                j2+=1; rest+='\n'+lines[j2]
            yield start+1, buf[:k], rest
            i=j2+1
        else: i+=1
for f in files:
    for ln,head,body in ctors((D/f).read_text()):
        mn=head[1:].split()[0]
        if not FAM.match(mn): continue
        if 'EVEX' in head: continue
        nb=re.sub(r'#.*','',body)
        called=[w for w in re.findall(r'\b(\w+)\s*\(',nb) if w in ops]
        print("%-18s %-10s %s:%d %s"%(mn,'CALLOTHER' if called else 'pcode',f,ln,','.join(called)))
