import re,html
S=open('content.md').read()
C=lambda c:('<code class="nw">' if len(c)<23 else '<code>')+html.escape(c)+'</code>'
def inline(s):
    keep=[]
    def k(x): keep.append(x); return f'\x00{len(keep)-1}\x00'
    s=re.sub(r'`([^`]+)`',lambda m:k(C(m[1])),s)
    s=html.escape(s,quote=False).replace("'",'’')
    s=re.sub(r'"([^"]*)"',r'“\1”',s)
    s=re.sub(r'(?<=[\da)]) ([+=^−]) (?=[\da(])','\u00a0\\1\u00a0',s)
    s=re.sub(r'\[([^\]]+)\]\(([^)]+)\)',lambda m:k(f'<a href="{m[2]}">')+m[1]+'</a>',s)
    s=re.sub('con-leche|SHA-256',r'<span class="nw">\g<0></span>',s).replace('2⁶⁴ − 1','2⁶⁴\u00a0−\u00a01')
    s=re.sub(r'\*([^*]+)\*',r'<em>\1</em>',s)
    return re.sub(r'\x00(\d+)\x00',lambda m:keep[int(m[1])],s)
slug=lambda t:re.sub(r'[^a-z0-9]+','-',t.lower()).strip('-')
CAP={
'overview':'The parts of both projects and how far each is verified. Select a row to read more.',
'run':'A run of `doppio` step by step, with the system calls recorded with the tool `strace`. The addresses are different on every run. Choose a file and go through the steps.',
'decl':'Checking the theorem `one_add_one`. Choose what the theorem claims and go through the steps. The order of the computation is simplified: Doppio takes the steps in an order of its own and has shortcuts. The `motive` argument of `N.rec`, which only states a type, is left out. The program accepts the first file and rejects the second, as in the figure.',
'chain':'The conclusions of the proof, from the exit status to the model. The line in blue is the one just reached, and the gray lines are still to come. The text below the list says why the blue line follows from the ones above it, and where the proof is.',
'bytes':'The first 16 instructions of a run. Each step shows the bytes at an address, the instruction that they decode to, and the registers after it. Registers and flags that the instruction has set are blue. `%` marks a register and `$` a number, and the target of a copy or a computation is written last.',
'loop':'The loop of `lps_has` on a small list. Choose a number to look for, and go from one start of the loop to the next. The states are computed on this page.',
'read':'You take the part of Linux and answer the calls of `read`. The buttons are answers that the contract allows. The bar shows how much of the file has been handed over.',
'check':'The seven steps of `check.sh`. Choose a fault to see which step notices it. The outcomes are those that the test `tools/check-planted` requires; neither it nor `check.sh` was run for this page.',
'split':'Three workers on the example. Choose a file, move the start of worker 2 and worker 3 between the positions 5 and 12, and leave out a position if you like. “Checked” means checked in full, “recorded” means added to the environment without a check, and a dash means that the worker did not reach the position. Blue marks the positions that belong to the worker, and yellow a position that belongs to nobody.',
'recombine':'The proof of `recombine` on the example. Each step uses what is known so far and the claim of one worker. Choose ranges with or without a gap.',
'fork':'The parent with three ranges, step by step. Choose what happens. The cuts 9 and 12 are set by hand to match the figures above, and the process numbers are examples. For this file `doppio-par-test` itself puts both cuts at 7, so its middle range is empty.'}
OV=[
('Part 1: Doppio',[
('con-leche','proved, by its own project','A proof checker written in Lean, with a proof that every file it accepts has a model.','con-leche'),
('The program `doppio`','proved, down to its bytes','A checker in assembly that accepts only what con-leche’s checking function accepts.','a-run-of-doppio'),
('The theorem `Doppio.sound`','checked by Lean','The statement about the program file with one particular SHA-256.','the-theorem'),
('The world outside the proof','assumed, partly tested','The processor, Linux and the meaning of the definitions cannot be proved right in Lean.','what-has-to-be-trusted'),
('The script `check.sh`','repeats the verification','It builds the proof again from the source and has it checked by Lean, con-leche and Doppio.','checking-the-proof-yourself')]),
('Part 2: Multithreaded Doppio',[
('The program `doppio-par`','tested, not proved','It parses the file once and checks parts of it in several processes.','parent-and-children'),
('The recombination theorem','proved','If every part is accepted, and every declaration belongs to a part, then con-leche accepts the whole file.','the-recombination-theorem'),
('The proof for `doppio-par`','not started, except for the row above','Its final statement is written down as a draft. The proof has to connect the program to the recombination theorem.','what-is-proved-and-what-is-missing')])]
num=0
def fig(n):
    global num; num+=1
    if n=='overview':
        b=''.join(f'<h4>{t}</h4><div class="rows">'+''.join(f'<details><summary><span>{inline(a)}</span><i>{s}</i></summary><p>{inline(x)} <a href="#{l}">Go to the section</a></p></details>' for a,s,x,l in r)+'</div>' for t,r in OV)
        b=f'<div id="f-overview">{b}</div>'
    else: b=f'<div class="box" id="f-{n}"></div>'
    return f'<figure>{b}<figcaption>Figure {num}. {inline(CAP[n])}</figcaption></figure>'
sec=[];part=[];out=[];numbered=False;n=0
UN={'The example','Overview','Sources'}
for t in re.findall(r'^(#{1,2}) (.*)$',S,re.M):
    if t[0]=='##' and t[1] not in UN: n+=1; part[-1][1].append((n,t[1]))
    elif t[0]=='#' and t[1].startswith('Part'): part.append((t[1],[]))
numof={t:i for _,l in part for i,t in l}
toc='<nav id="contents" aria-label="Contents"><h2>Contents</h2>'+''.join(f'<h3>{p}</h3><ol start="{l[0][0]}">'+''.join(f'<li><a href="#{slug(t)}">{inline(t)}</a></li>' for _,t in l)+'</ol>' for p,l in part)+'</nav>'
fences=[]
S2=re.sub(r'```(\w+)\n(.*?)```',lambda m:(fences.append((m[1],m[2].rstrip('\n'))),f'\x01{len(fences)-1}')[1],S,flags=re.S)
for b in re.split(r'\n\s*\n',S2.strip()):
    b=b.strip()
    if b[0]=='\x01':
        l,c=fences[int(b[1:])]; assert max(map(len,c.split('\n')))<=44,c
        out.append(f'<pre><code>{html.escape(c)}</code></pre>')
    elif b=='{{contents}}': out.append(toc)
    elif m:=re.fullmatch(r'\{\{fig:(\w+)\}\}',b): out.append(fig(m[1]))
    elif b.startswith('## '):
        t=b[3:]; out.append(f'<h2 id="{slug(t)}">'+(f'{numof[t]}. ' if t in numof else '')+f'{inline(t)}</h2>')
    elif b.startswith('# '):
        t=b[2:]; out.append(f'<h1>{t}</h1>' if not t.startswith('Part') else f'<h2 class="part">{t}</h2>')
    elif b[0]=='|':
        r=[[c.strip() for c in l.strip('|').split('|')] for l in b.split('\n')]; k=len(r[0])
        cls='small' if b.startswith('| Position') else 'stack' if k>=3 or b.startswith(('| Assumption','| Kind')) else ''
        lab=cls=='stack' and k>=3
        out.append(f'<table class="{cls}"><thead><tr>'+''.join(f'<th>{inline(c)}</th>' for c in r[0])+'</tr></thead><tbody>'+''.join('<tr>'+''.join(f'<td'+(f' data-l="{html.escape(r[0][i].replace(chr(96),''))}"' if lab and i else '')+f'>{inline(c)}</td>' for i,c in enumerate(x))+'</tr>' for x in r[2:])+'</tbody></table>')
    elif b[0:2]=='- ': out.append('<ul>'+''.join(f'<li>{inline(x)}</li>' for x in re.split(r'^- ',b,flags=re.M)[1:])+'</ul>')
    elif re.match(r'1\. ',b): out.append('<ol>'+''.join(f'<li>{inline(x)}</li>' for x in re.split(r'^\d+\. ',b,flags=re.M)[1:])+'</ol>')
    else: out.append(f'<p>{inline(b)}</p>')
T='Doppio and Multithreaded Doppio'
D='An interactive explanation of Doppio, a Lean proof checker written in x86-64 assembly with a proof about the bytes of its program file, and of Multithreaded Doppio, a parallel fork. It covers how both programs work, the steps of the verification, what has to be trusted, and what is not yet proved about the parallel version.'
bar=f'<div id="bar"><a href="#top">{T}</a><span><a href="#contents">Contents</a><button id="ask" hidden aria-expanded="false" aria-controls="qa">Ask</button></span></div>'
open('index.html','w').write(f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>{T}</title>
<meta name="claude:search" content="{html.escape(D)}">
<meta name="viewport" content="width=device-width, initial-scale=1">
{open('style.html').read()}</head>
<body id="top">{bar}
<main>
{chr(10).join(out)}
</main>
<script>
{open('figures.js').read()}</script>
{open('ask.html').read()}</body></html>
''')
print(num,'figures',n,'sections')
