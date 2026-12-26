{
const $ = i => document.getElementById(i);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));

// Colors for Lean, assembly and JSON. Takes text, returns escaped HTML.
const RX = /(--\s[^\n]*|#\s[^\n]*)|("(?:[^"\\\n]|\\.)*")|(0x[0-9a-f]+⋯?|\$-?\d+|(?<![\w.%])\d+(?![\w.]))|(\b(?:prelude|inductive|where|noncomputable|def|theorem|fun|structure|Type|Prop|sorry|if|then|else)\b)|((?<![\w.])(?:movq|movl|cmpq|cmpl|cmpb|cmovaq|xorl|addq|incq|testq|jmp|jae|jne|je|callq|retq|syscall)\b)|(\b(?:List|Nat|Env|Declaration|NatOpPinSet|CheckerOps|PureRun|WorkerClaim|SoundnessPar|Soundness|Doppio\.(?:sound|safe)|recombine_loop|recombine|propext|Quot|Classical|System\.Platform\.numBits|checkDecl|pureOps|checkDeclsPure|envAt|Eq|Empty|False|Bool|openat|read|mmap|madvise|write|exit_group|clone|wait4|prctl)\b(?:\.\w+)*(?!__))/g;
const color = s => { let out = '', at = 0; if (/^[\w.-]+(\/[\w.-]+)+$/.test(s)) return esc(s).replace(/\//g, '/<wbr>');
  for (const m of String(s).matchAll(RX)) { const k = ['com','num','num','kw','kw','name'][m.slice(1).findIndex(x => x !== undefined)];
    out += esc(s.slice(at, m.index)) + `<span class="${k}">${esc(m[0])}</span>`; at = m.index + m[0].length; }
  return out + esc(s.slice(at)); };
self.pageColor = color;
document.querySelectorAll('main code').forEach(e => { e.innerHTML = color(e.textContent); });
const co = s => `<code${s.length < 23 ? ' class="nw"' : ''}>${color(s)}</code>`;
const rich = s => s.split(/`([^`]+)`/).map((x, i) => i % 2 ? co(x) : esc(x).replace(/con-leche|SHA-256/g, '<span class="nw">$&</span>')).join('');

// A figure with choices and steps. o = {id, picks:[[key,label]], count(key), draw(key,i), extra}
const states = {};
self.figureStates = () => Object.values(states).map(f => f()).filter(Boolean).join('\n');
function stepper(o) {
  const root = $(o.id), picks = o.picks || [];
  let key = picks.length ? picks[0][0] : '', i = 0;
  root.innerHTML = (picks.length ? `<div class="pick" role="group" aria-label="${esc(o.pickLabel)}">${picks.map(([k, l]) => `<button data-k="${k}">${esc(l)}</button>`).join('')}</div>` : '') +
    `<div class="view"></div><div class="ctl"><button data-m="-1">Back</button><button class="go" data-m="1">Next step</button><span aria-live="polite"></span></div>`;
  const view = root.querySelector('.view'), [back, next] = root.querySelectorAll('.ctl button'), n = root.querySelector('.ctl span');
  const draw = () => { view.innerHTML = o.draw(key, i); const c = o.count(key); n.textContent = `${i + 1} of ${c}`; back.disabled = i == 0; next.disabled = i == c - 1;
    root.querySelectorAll('.pick button').forEach(b => b.setAttribute('aria-pressed', b.dataset.k == key)); };
  root.onclick = e => { const b = e.target.closest('button'); if (!b) return;
    if (b.dataset.k !== undefined) { key = b.dataset.k; i = 0; } else i = Math.max(0, Math.min(o.count(key) - 1, i + +b.dataset.m)); draw(); };
  const reserve = () => { let h = 0; view.style.minHeight = ''; for (const k of picks.length ? picks.map(p => p[0]) : ['']) for (let j = 0; j < o.count(k); j++) { view.innerHTML = o.draw(k, j); h = Math.max(h, view.offsetHeight); }
    view.style.minHeight = h + 'px'; draw(); };
  sizes.push(reserve); draw();
  states[o.id] = () => `${o.name} is at step ${i + 1} of ${o.count(key)}${picks.length ? `, with "${picks.find(p => p[0] == key)[1]}" chosen` : ''}: ${view.innerText.replace(/\s+/g, ' ').slice(0, 500)}`;
}
const sizes = []; let width = 0;
const resize = () => { if (innerWidth != width) { width = innerWidth; sizes.forEach(f => f()); } };
addEventListener('resize', resize);

// ---- a run of doppio
{
  const G = '22548578304', W = '22550675456';
  const files = {tiny: ['tiny.ndjson', '8407'], wrong: ['altered.ndjson', '8405'], none: ['missing.ndjson', '']};
  const steps = k => { const [f, n] = files[k], ok = k == 'tiny';
    const s = [
      ['Read the command line', [], `The start code finds the file name \`${f}\`. The option \`--work-gib\`, which sets the amount of memory, is not given, so the program will reserve 21 GiB of addresses for the file and 21 GiB for its work.`, 'If this step fails, the exit status is 125.'],
      ['Open the file', [`openat(AT_FDCWD, "${f}", O_RDONLY)`, k == 'none' ? '-1 (No such file or directory)' : '3'], k == 'none' ? 'There is no such file, so Linux answers with an error. The exit status will be 125.' : '`AT_FDCWD` means that the name is looked up in the current directory, and `O_RDONLY` that the file will only be read. Linux answers with the number 3, which stands for the open file from now on.', k == 'none' ? '' : 'If this step fails, the exit status is 125.']];
    if (k == 'none') return [...s, ['Exit', ['exit_group(125)', ''], 'Doppio prints “doppio: cannot open the input file” and ends with 125. It has checked nothing and says nothing about any file.', '']];
    return [...s,
      ['Get memory for the file', [`mmap(NULL, ${G}, ...)`, '0x7f7c4ac00000'], '22548578304 bytes are 21 GiB. `NULL` leaves the choice of the address to Linux. Real memory is used only for the parts that the program touches.', 'If this step fails, the exit status is 125.'],
      ['Read to the end', [`read(3, ..., ${G})`, n, `read(3, ..., ${22548578304 - +n})`, '0'], `The first answer is ${n} bytes. Doppio asks again until the answer is 0, which means that the file has ended. It never asks Linux how long the file is.`, 'If this step fails, the exit status is 125. A file that fills the reserved memory also gives 125, so Doppio itself never cuts a file short.'],
      ['Get memory for the work', [`mmap(NULL, ${W}, ...)`, '0x7f770aa00000'], 'This is the work region, 21 GiB and 2 MiB. All tables of the checker are placed in it. The program calls Linux for no other memory.', 'If this step fails, the exit status is 125.'],
      ['Parse', [], '`cl_parse` reads the bytes and builds the tables of names, terms and declarations in the work region. It returns 4, which means “parsed”. The list has 13 declarations: five built-in ones and eight from the file.', 'If the file cannot be parsed, `cl_parse` returns 1, 2 or 3, and that is the exit status.'],
      ['Give the file’s memory back', [`madvise(0x7f7c4ac00000, ..., MADV_DONTNEED)`, '0'], '`MADV_DONTNEED` tells Linux that the contents are not needed any more. The rest of the run uses only the tables.', 'If this step fails, the exit status is 125.'],
      ['Check', [], ok ? '`cl_fold` checks the 13 declarations in order. All of them are right, and it returns 0.' : '`cl_fold` checks the declarations in order. At position 11 the proof of `one_add_one` does not fit its statement 1 + 1 = 1, and it returns 1. Position 12 is not looked at.', ok ? 'If a declaration cannot be accepted, `cl_fold` returns 1, 2 or 3, and that is the exit status.' : ''],
      ['Print and exit', [`write(1, "verdict ${ok ? 0 : 1}\\n", 10)`, '10', `exit_group(${ok ? 0 : 1})`, ''], ok ? 'The first argument, 1, stands for the standard output. The exit status is 0: the file is accepted, and the theorem applies.' : 'The first argument, 1, stands for the standard output. The exit status is 1: the file is rejected.', 'If the printing fails, the exit status is the same. It is the answer, and the printed line only repeats it.']]; };
  stepper({id: 'f-run', name: 'Figure 2 (a run of Doppio)', pickLabel: 'File', picks: [['tiny', 'The example'], ['wrong', 'The altered copy'], ['none', 'A missing file']],
    count: k => steps(k).length,
    draw: (k, i) => { const [t, c, x, f] = steps(k)[i]; let calls = '';
      for (let j = 0; j < c.length; j += 2) calls += `<div class="call">${co(c[j])}${c[j + 1] ? `<span>Linux answers ${co(c[j + 1])}</span>` : ''}</div>`;
      return `<h4>${esc(t)}</h4>${calls || '<div class="call none">No system call</div>'}<p>${rich(x)}</p>${f ? `<p class="mute">${rich(f)}</p>` : ''}`; }});
}

// ---- checking one declaration
{
  const L0 = 'add one one', R = 'N.rec one (fun _ s => N.succ s) ';
  const S = {
    right: [
      ['The name and the statement', '', '', 'The name `one_add_one` is not in the environment yet. All names in the statement are known: `Same`, `add`, `one` and `two`. The statement is itself a well-formed term.', 'Same (add one one) two'],
      ['The statement is a proposition', '', '', 'Doppio computes the type of the statement. It is `Prop`, the type of propositions, so the statement can belong to a theorem.', 'Same (add one one) two : Prop'],
      ['The type of the proof', 'Same (add one one) (add one one)', 'Same (add one one) two', 'The file says only `Same.refl`, and Lean has filled in the argument `add one one`. By the declaration of `refl` it proves that `add one one` is the same as itself.'],
      ['Compare', L0, 'two', 'Both terms begin with `Same (add one one)`. What is left is the last argument. The names differ, so Doppio has to compute.'],
      ['Unfold the definitions', R + 'one', 'N.succ one', '`add` and `two` are replaced by their definitions. On the left, `N.rec` counts down its last argument, which is `one`.'],
      ['Apply the rule for succ', 'N.succ (' + R + 'N.zero)', 'N.succ one', '`one` is `N.succ N.zero`. The rule of `N.rec` for `succ` puts one `N.succ` in front and goes on with `N.zero`.'],
      ['Apply the rule for zero', 'one', 'one', 'Both sides begin with `N.succ`, so the insides are compared. On the left, the rule for `zero` gives the start value `one`. The two sides are equal.'],
      ['Record', '', '', 'The theorem is right. Its name and statement are added to the environment, where `sum_again` will find them. The proof is not needed again.', 'one_add_one : Same (add one one) two']],
    wrong: [
      ['The name and the statement', '', '', 'The name `one_add_one` is not in the environment yet. All names in the statement are known. The statement is false, but it is a well-formed term.', 'Same (add one one) one'],
      ['The statement is a proposition', '', '', 'Doppio computes the type of the statement. It is `Prop`, the type of propositions, so the statement can belong to a theorem.', 'Same (add one one) one : Prop'],
      ['The type of the proof', 'Same (add one one) (add one one)', 'Same (add one one) one', 'The proof is the same as before, `Same.refl` applied to `add one one`. It proves that `add one one` is the same as itself.'],
      ['Compare', L0, 'one', 'Both terms begin with `Same (add one one)`. What is left is the last argument.'],
      ['Unfold the definitions', R + 'one', 'N.succ N.zero', '`add` and `one` are replaced by their definitions.'],
      ['Apply the rule for succ', 'N.succ (' + R + 'N.zero)', 'N.succ N.zero', 'The rule of `N.rec` for `succ` puts one `N.succ` in front and goes on with `N.zero`.'],
      ['Apply the rule for zero', 'one', 'N.zero', 'Both sides begin with `N.succ`, so the insides are compared. On the left, the rule for `zero` gives `one`, which is `N.succ N.zero`. On the right is `N.zero`. A successor and zero are never equal.'],
      ['Reject', '', '', 'The proof does not prove the statement. Doppio ends the whole run with the exit status 1, and nothing is recorded.', 'exit status 1']]};
  stepper({id: 'f-decl', name: 'Figure 3 (checking one_add_one)', pickLabel: 'Claim of one_add_one', picks: [['right', 'Claim: 1 + 1 = 2'], ['wrong', 'Claim: 1 + 1 = 1']], count: () => 8,
    draw: (k, i) => { const [t, a, b, x, one] = S[k][i];
      return `<h4>${t}</h4>` + (one ? `<pre class="wrap">${color(one)}</pre>` : `<dl class="two"><dt>${i == 2 ? 'Type of the proof' : 'From the proof'}</dt><dd>${co(a)}</dd><dt>${i == 2 ? 'Statement' : 'From the statement'}</dt><dd>${co(b)}</dd></dl>`) + `<p>${rich(x)}</p>`; }});
}

// ---- from the exit status to the model
{
  const C = [
    ['The program file with this SHA-256 ended with the exit status 0.', 'This is what you observe. The SHA-256 can be computed for the file on your disk.', ''],
    ['The assembly program, start code and checker together, ended with 0.', 'The bytes of the file, decoded, are this assembly program and six short routines for the system calls. Lean’s kernel checks this byte by byte.', '`binaryLayer` in `Doppio/Bytes/Binary/Layer.lean`'],
    ['`cl_fold` returned 0, and the input had been read until Linux answered 0.', 'The start code leaves with 0 only in this case. The proof follows it from the first instruction and covers every answer of Linux.', '`start_ends` in `Doppio/Start/Whole.lean`'],
    ['con-leche’s `checkDeclsPure` accepts the declarations.', 'When `cl_parse` returns 4 and `cl_fold` then returns 0, con-leche’s function accepts the same input. This is nearly all of the proof.', '`version37_two_step_own` in `ConLecheX86/Check/FinalTwoStepOwn.lean`'],
    ['The declarations have a model.', 'This is con-leche’s own main theorem, carried over from the faster function that con-leche’s program runs to the plain one. It holds in every set theory of the required kind.', '`model_of_checkDeclsPure` in `Doppio/Model.lean`'],
    ['No declared constant has the type `False` or `Empty`.', 'Both types denote the empty set in a model, and a constant has to be a member of the set that its type denotes.', '`no_false_of_checkDeclsPure` in `Doppio/Model.lean`']];
  stepper({id: 'f-chain', name: 'Figure 4 (the parts of the proof)', count: () => 6,
    draw: (k, i) => `<ol class="chain">${C.map((c, j) => `<li class="${j < i ? '' : j == i ? 'now' : 'later'}">${rich(c[0])}</li>`).join('')}</ol><p>${rich(C[i][1])}</p><p class="mute">${C[i][2] ? 'In the repository: ' + rich(C[i][2]) : 'No theorem is needed for this line.'}</p>`});
}

// ---- the first instructions, with register values recorded in a debugger
{
  const A = '7fffffffbbb1';
  const T = [ // address, bytes, instruction, text, registers changed
    ['401000', '4c 8b 34 24', 'movq 0(%rsp), %r14', 'Copy the 8 bytes at the address in `rsp` to `r14`. Linux has put the number of arguments there. It is 2: the name of the program and the name of the file.', {r14: '2'}],
    ['401004', '31 db', 'xorl %ebx, %ebx', 'Set `rbx` to 0. This will hold the address of the file name; 0 means that none has been found.', {rbx: '0', carry: '0', zero: '1'}],
    ['401006', '41 bc 15 00 00 00', 'movl $21, %r12d', 'Set `r12` to 21, the number of GiB to reserve if the command line does not say otherwise. The byte `15` is 21 in hexadecimal.', {r12: '21'}],
    ['40100c', 'bd 01 00 00 00', 'movl $1, %ebp', 'Set `rbp` to 1, the number of the argument to look at next. Argument 0 is the name of the program.', {rbp: '1'}],
    ['401011', '4c 39 f5', 'cmpq %r14, %rbp', 'Compare `rbp` with `r14`. 1 is below 2, which sets the carry flag.', {carry: '1', zero: '0'}],
    ['401014', '0f 83 de 00 00 00', 'jae _start__parsed', 'Jump if `rbp` is not below `r14`. The carry flag is 1, so there is no jump.', {}],
    ['40101a', '48 8b 74 ec 08', 'movq 8(%rsp,%rbp,8), %rsi', 'Copy the address of argument 1 to `rsi`. At this address stand the letters `tiny.ndjson`.', {rsi: A}],
    ['40101f', '80 3e 2d', 'cmpb $45, 0(%rsi)', 'Compare the first letter of the argument with 45, the code of the character “-”. The letter is a “t”, code 116.', {carry: '0', zero: '0'}],
    ['401022', '0f 85 bc 00 00 00', 'jne _start__file', 'Jump if they were not equal. An argument that does not begin with “-” is the file name, so the program jumps to the address 4010e4.', {}],
    ['4010e4', '48 85 db', 'testq %rbx, %rbx', 'Set the zero flag to 1 if `rbx` is 0. The carry flag becomes 0.', {carry: '0', zero: '1'}],
    ['4010e7', '0f 85 ad 01 00 00', 'jne _start__unknown', 'Jump to an error message if a file name had been found before. None had, so there is no jump.', {}],
    ['4010ed', '48 89 f3', 'movq %rsi, %rbx', 'Keep the address of the file name in `rbx`.', {rbx: A}],
    ['4010f0', '48 ff c5', 'incq %rbp', 'Go on to the next argument.', {rbp: '2', zero: '0'}],
    ['4010f3', 'e9 19 ff ff ff', 'jmp _start__arg', 'Jump back to the address 401011. The four bytes `19 ff ff ff` are the distance, −231, counted from the end of this instruction.', {}],
    ['401011', '4c 39 f5', 'cmpq %r14, %rbp', 'Compare again. Both are 2, which sets the zero flag. The carry flag is 0.', {carry: '0', zero: '1'}],
    ['401014', '0f 83 de 00 00 00', 'jae _start__parsed', 'This time the program jumps, because `rbp` is not below `r14`. All arguments have been read. The next system call will open the file.', {}]];
  const names = ['r14', 'rbx', 'r12', 'rbp', 'rsi', 'carry', 'zero'];
  stepper({id: 'f-bytes', name: 'Figure 5 (the first instructions)', count: () => T.length,
    draw: (k, i) => { const r = {r14: '0', rbx: '0', r12: '0', rbp: '0', rsi: '0', carry: '0', zero: '0'}; for (let j = 0; j <= i; j++) Object.assign(r, T[j][4]);
      const [a, b, c, x, ch] = T[i];
      return `<dl class="two"><dt>Address</dt><dd>${co(a).replace(/<\/?span[^>]*>/g, '')}</dd><dt>Bytes</dt><dd><code>${b}</code></dd><dt>Decoded</dt><dd>${co(c)}</dd></dl><p>${rich(x).replace(/<code>(15|19 ff ff ff)<\/code>/, '<code>$1</code>')}</p>
        <dl class="regs">${names.map(n => `<div class="${n in ch ? 'on' : ''}"><dt>${n.length < 4 ? `<code>${n}</code>` : n + ' flag'}</dt><dd><code>${r[n]}</code></dd></div>`).join('')}</dl>`; }});
}

// ---- lps_has, computed
{
  const L = {yes: [[6, 12, 35, 14], 35], no: [[6, 12, 35, 14], 8], empty: [[], 8]};
  const run = k => { const [as, h] = L[k], s = []; let c = 0;
    for (;;) { s.push({c, at: 'loop'}); if (c >= as.length) { s.push({c, at: 'no'}); return s; } if (as[c] == h) { s.push({c, at: 'yes'}); return s; } c++; } };
  stepper({id: 'f-loop', name: 'Figure 6 (the loop of lps_has)', pickLabel: 'List and number', picks: [['yes', 'Look for 35'], ['no', 'Look for 8'], ['empty', 'Empty list']], count: k => run(k).length,
    draw: (k, i) => { const [as, h] = L[k], {c, at} = run(k)[i];
      const cells = as.length ? as.map((a, j) => `<span class="${j < c ? 'seen' : j == c && at != 'no' ? 'cur' : ''}">${a}</span>`).join('') : '<em>no entries</em>';
      const seen = c == 0 ? 'No entry has been looked at, so the invariant holds: the number cannot be among the first 0 entries.' : `${h} is not among the first ${c} ${c == 1 ? 'entry' : 'entries'}, so the invariant holds.`;
      const x = at == 'loop' ? seen : at == 'yes' ? `Entry ${c}, counted from 0, is ${h}. The function returns 1, and the contract holds, because ${h} is in the list.`
        : `\`rcx\` has reached the length of the list. The invariant says that ${h} is not among the first ${c} entries, and these are all entries. The function returns 0, and the contract holds.`;
      return `<h4>${at == 'loop' ? `Start of the loop, round ${c + 1}` : `Return ${at == 'yes' ? 1 : 0}`}</h4><div class="cells">${cells}</div>
        <dl class="regs"><div><dt><code>edx</code></dt><dd><code>${h}</code></dd></div><div><dt><code>rsi</code></dt><dd><code>${as.length}</code></dd></div><div class="${at == 'loop' ? 'on' : ''}"><dt><code>rcx</code></dt><dd><code>${c}</code></dd></div><div class="${at == 'loop' ? '' : 'on'}"><dt><code>rax</code></dt><dd><code>${at == 'loop' ? '?' : at == 'yes' ? 1 : 0}</code></dd></div></dl>
        <p>${rich(x)}</p><p class="mute">Entries not looked at: ${as.length - c - (at == 'yes' ? 1 : 0)}</p>`; }});
}

// ---- you answer `read`
{
  const N = 8407, root = $('f-read'); let log, got, end;
  root.innerHTML = `<div class="view"></div><div class="ctl"><button data-a="some">Hand over 1000 bytes</button><button data-a="rest">Hand over the rest</button><button data-a="zero">Answer 0</button><button data-a="err">Answer with an error</button><button data-a="new">Start again</button></div>`;
  const view = root.querySelector('.view'), b = a => root.querySelector(`[data-a=${a}]`);
  const html = () => { const left = N - got;
    const x = end == 'err' ? 'Doppio ends with the exit status 125. The theorem says nothing about this status.'
      : end == 'zero' && left ? `Doppio takes this as the end of the file and goes on to the parser with ${got} bytes. The theorem allows this run. A yes would then be about these ${got} bytes and not about the whole file. Linux itself answers 0 only at the end of a file, but a program that intercepts system calls can do otherwise, so this is one of the assumptions.`
      : end == 'zero' ? 'Doppio has the whole file and goes on to the parser. How the file was cut into pieces makes no difference.'
      : !log.length ? `The file has ${N} bytes, and Doppio has asked for all of it. What does Linux answer?`
      : left ? `Doppio has ${got} of ${N} bytes. It cannot know whether there are more, so it asks again.` : `Doppio has all ${N} bytes, but it only knows this when Linux answers 0. It asks again.`;
    return `<h4>${end ? 'The reading is over' : `Call ${log.length + 1} of read`}</h4><div class="bar" role="img" aria-label="${got} of ${N} bytes read"><i style="width:${100 * got / N}%"></i></div><p class="mute">${got} of ${N} bytes. Answers so far: ${log.length ? log.join(', ') : 'none'}</p><p>${x}</p>`; };
  const draw = () => { view.innerHTML = html(); const left = N - got; b('some').disabled = end || left < 1000; b('rest').disabled = end || !left; b('zero').disabled = b('err').disabled = !!end; b('new').disabled = !log.length; };
  const reset = () => { log = []; got = 0; end = ''; };
  root.onclick = e => { const a = e.target.dataset?.a; if (!a) return;
    if (a == 'new') reset(); else if (a == 'err') { log.push('error'); end = 'err'; } else if (a == 'zero') { log.push('0'); end = 'zero'; }
    else { const n = a == 'some' ? 1000 : N - got; got += n; log.push(n); } draw(); };
  reset(); draw();
  sizes.push(() => { const s = [log, got, end]; [log, got, end] = [[1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0], 8000, 'zero']; view.style.minHeight = ''; view.innerHTML = html(); view.style.minHeight = view.offsetHeight + 'px'; [log, got, end] = s; draw(); });
  states.read = () => `Figure 7 (answers of read): ${view.innerText.replace(/\s+/g, ' ')}`;
}

// ---- check.sh
{
  const S = [['1', 'binary', 'Compares the SHA-256 of the program with the one in the settings file `check.conf`.'], ['2', 'build', 'Has Lean check every proof from the beginning, and refuses any warning about `sorry`.'], ['3', 'statement', 'Compares the theorem with the statement in `check.conf`, which contains the program’s SHA-256, and refuses any axiom except Lean’s three standard ones.'],
    ['4', 'export', 'Writes the theorem and everything it rests on to a file, and refuses any axiom in it except the same three.'], ['5', 'con-leche', 'Has con-leche check every declaration of that file.'], ['6', 'comparison', 'Compares the theorem in the file with the statement of step 3, including the definitions that it uses.'], ['7', 'doppio', 'Has Doppio check the file, which holds the proof about Doppio itself.']];
  const F = { // fault: [label, results of steps 1 to 7, last line, exit status, text]
    none: ['Nothing is wrong', 'ppppppp', 'CHECKED', 0, 'Every step passes.'],
    bin: ['The program was changed', 'r', 'FAILED', 1, 'The theorem is about one sequence of bytes. A program that differs in one byte has another SHA-256, and the script stops at once.'],
    sorry: ['A proof is missing', 'pr', 'FAILED', 1, 'Somewhere a proof is replaced by `sorry`. Lean accepts such a file with a warning, and the script refuses the warning.'],
    axiom: ['An extra axiom', 'ppr', 'FAILED', 1, 'The theorem was derived from an axiom that someone added. Lean lists the axioms of a theorem, and the script compares the list.'],
    hide: ['A hidden axiom', 'pppr', 'FAILED', 1, 'A file changes the command that lists axioms, so that it leaves the added one out. The exported file still holds the axiom.'],
    kernel: ['An unchecked proof', 'pppprpr', 'FAILED', 1, 'A theorem was put into Lean with its kernel switched off. con-leche and Doppio check the export on their own, and both reject it.'],
    words: ['A misleading notation', 'pppppr' + 'p', 'FAILED', 1, 'A file changes what the words of the statement stand for. The statement looks right on the screen, but the theorem in the export says something else.'],
    silent: ['Doppio gives no answer', 'ppppppn', 'NOT CONFIRMED', 3, 'Nothing was refuted, but one checker is missing. The script does not say CHECKED.']};
  const root = $('f-check'); let k = 'none';
  root.innerHTML = `<div class="pick" role="group" aria-label="Fault">${Object.entries(F).map(([a, f]) => `<button data-k="${a}">${f[0]}</button>`).join('')}</div><div class="view"></div>`;
  const view = root.querySelector('.view'), word = {p: 'passes', r: 'refuses', n: 'no answer'};
  const html = k => { const [, r, last, st, x] = F[k];
    return `<p>${rich(x)}</p><p class="mute">Last line of the script: ${last}. Exit status ${st}.</p><table class="steps"><thead><tr><th></th><th>Step</th><th>Result</th></tr></thead><tbody>${S.map(([n, name, d], i) => `<tr class="${r[i] == 'r' || r[i] == 'n' ? 'hit' : r[i] ? '' : 'off'}"><td>${n}</td><td><b>${name}</b><br>${rich(d)}</td><td>${word[r[i]] || 'not run'}</td></tr>`).join('')}</tbody></table>`; };
  const draw = () => { view.innerHTML = html(k); root.querySelectorAll('.pick button').forEach(b => b.setAttribute('aria-pressed', b.dataset.k == k)); };
  root.onclick = e => { const b = e.target.closest('[data-k]'); if (b) { k = b.dataset.k; draw(); } };
  sizes.push(() => { let h = 0; view.style.minHeight = ''; for (const j in F) { view.innerHTML = html(j); h = Math.max(h, view.offsetHeight); } view.style.minHeight = h + 'px'; draw(); });
  draw(); states.check = () => `Figure 8 (check.sh) shows the fault "${F[k][0]}".`;
}

// ---- the division among three workers. The rule is the one of decl_kind.s and cl_fold.
const NAMES = ['Eq', 'Nat', 'Empty', 'False', 'Bool', 'N', 'Same', 'add', 'add_zero', 'one', 'two', 'one_add_one', 'sum_again'], ALWAYS = p => p < 7, END = 13;
{
  const BAD = {tiny: -1, wrong: 11, ind: 5}; let f = 'wrong', a = 9, b = 12, gap = false;
  const root = $('f-split');
  root.innerHTML = `<div class="pick" role="group" aria-label="File"><span>File</span><button data-f="wrong">Altered copy (1 + 1 = 1)</button><button data-f="tiny">Correct</button><button data-f="ind">Damaged N</button></div>
    <div class="pick" role="group" aria-label="Ranges"><span>Ranges</span><button data-g="">No gap</button><button data-g="1">Gap before worker 3</button></div>
    <div class="cuts"><span>Worker 2 starts at</span><button data-c="a-" aria-label="Worker 2 starts one earlier">−</button><b id="cut-a"></b><button data-c="a+" aria-label="Worker 2 starts one later">+</button></div>
    <div class="cuts"><span>Worker 3 starts at</span><button data-c="b-" aria-label="Worker 3 starts one earlier">−</button><b id="cut-b"></b><button data-c="b+" aria-label="Worker 3 starts one later">+</button></div><div class="view"></div>`;
  const view = root.querySelector('.view');
  const compute = () => { const hi2 = gap ? b - 1 : b, R = [[0, a], [a, hi2], [b, Infinity]];
    const W = R.map(([lo, hi]) => { const cells = []; let st = 0;
      for (let p = 0; p < END; p++) { if (st || p >= hi) { cells.push(''); continue; } const chk = p >= lo || ALWAYS(p); if (chk && p == BAD[f]) { st = 1; cells.push('wrong'); } else cells.push(chk ? 'checked' : 'recorded'); }
      return {lo, hi, cells, st}; });
    const owner = p => R.findIndex(([lo, hi]) => p >= lo && p < hi), first = W.find(w => w.st);
    return {W, owner, final: first ? first.st : 0, hole: [...Array(END).keys()].filter(p => owner(p) < 0)}; };
  const html = () => { const {W, owner, final, hole} = compute();
    const row = (label, ps) => `<tr class="${ps.some(p => hole.includes(p)) ? 'hole' : ''}"><th scope="row">${label}</th>${W.map((w, i) => { const c = w.cells[ps[0]]; return `<td class="${c || 'nil'}${c && ps.some(p => owner(p) == i) ? ' own' : ''}">${c || '–'}</td>`; }).join('')}</tr>`;
    const say = f == 'tiny' ? (hole.length ? `The answer happens to be right, but position ${hole[0]} belongs to no worker. Nobody checked \`${NAMES[hole[0]]}\`, so this answer proves nothing.` : 'Every position belongs to a worker, and every worker says yes.')
      : f == 'ind' ? `The declaration of \`N\` was damaged. Every worker that reaches an inductive type checks it, so ${W.every(w => w.st) ? 'all three say no' : 'only the workers whose range ends after position 5 say no'}.`
      : final == 0 ? 'A wrong yes. Position 11 belongs to no worker, so nobody checked `one_add_one`. The last worker accepts `sum_again`, which would be right if `one_add_one` were. This is what the proof has to rule out.'
      : (w => `Worker ${w + 1} owns \`one_add_one\` and says no.` + (owner(12) != w ? ` Worker ${owner(12) + 1} says yes: it recorded \`one_add_one\` without checking it, and \`sum_again\` would be right if \`one_add_one\` were.` : '') + (hole.length ? ` Position ${hole[0]} belongs to no worker.` : ''))(owner(11));
    return `<table class="grid"><thead><tr><th></th>${W.map((w, i) => `<th>Worker ${i + 1}</th>`).join('')}</tr></thead><tbody>${row('0–4 built in', [0, 1, 2, 3, 4])}${NAMES.slice(5).map((n, i) => row(`${i + 5} <code>${n}</code>`, [i + 5])).join('')}
      <tr class="ans"><th scope="row">Answer</th>${W.map(w => `<td>${w.st ? '1 (no)' : '0 (yes)'}</td>`).join('')}</tr></tbody></table><p><b>Final answer: ${final ? '1 (no)' : '0 (yes)'}.</b> ${rich(say)}</p>`; };
  const draw = () => { view.innerHTML = html(); $('cut-a').textContent = a; $('cut-b').textContent = b;
    root.querySelectorAll('[data-f]').forEach(x => x.setAttribute('aria-pressed', x.dataset.f == f)); root.querySelectorAll('[data-g]').forEach(x => x.setAttribute('aria-pressed', !!x.dataset.g == gap));
    const d = c => root.querySelector(`[data-c="${c}"]`); d('a-').disabled = a <= 5; d('a+').disabled = a >= b - 1; d('b-').disabled = b <= a + 1; d('b+').disabled = b >= END - 1; };
  root.onclick = e => { const x = e.target.closest('button'); if (!x) return; const d = x.dataset;
    if (d.f) f = d.f; if (d.g !== undefined) gap = !!d.g; if (d.c) { const s = d.c[1] == '+' ? 1 : -1; if (d.c[0] == 'a') a += s; else b += s; } draw(); };
  sizes.push(() => { const s = [f, a, b, gap]; let h = 0; view.style.minHeight = ''; for (f in BAD) for (gap of [false, true]) for ([a, b] of [[9, 12], [9, 11], [5, 12]]) { view.innerHTML = html(); h = Math.max(h, view.offsetHeight); } [f, a, b, gap] = s; view.style.minHeight = h + 'px'; draw(); });
  draw(); self.splitTest = (F, A, B, G) => { const s = [f, a, b, gap]; [f, a, b, gap] = [F, A, B, G]; const r = compute(); [f, a, b, gap] = s; return [r.final, r.W.map(w => w.st)]; };
  states.split = () => `Figure 9 (three workers): ${view.innerText.replace(/\s+/g, ' ')}`;
}

// ---- recombination, one position after the other
{
  const own = (k, p) => p < 9 ? 1 : p < (k == 'gap' ? 11 : 12) ? 2 : p < 12 ? 0 : 3;
  const seq = k => k == 'gap' ? [0, 5, 6, 7, 8, 9, 10, 11] : [0, 5, 6, 7, 8, 9, 10, 11, 12, 13];
  stepper({id: 'f-recombine', name: 'Figure 10 (the induction)', pickLabel: 'Ranges', picks: [['full', 'No gap'], ['gap', 'Position 11 left out']], count: k => seq(k).length,
    draw: (k, i) => { const p = seq(k)[i], w = own(k, p), done = p == 13;
      const row = (label, q, last) => { const o = own(k, q), ok = last < p || (q == p && w); return `<tr class="${q == p ? 'now' : ''}"><td>${label}</td><td>${o ? 'worker ' + o : 'nobody'}</td><td>${ok ? 'accepted' : q == p ? 'not proved' : ''}</td></tr>`; };
      const nm = `\`${NAMES[p]}\``;
      const x = done ? 'All 13 declarations are accepted by con-leche. This is the conclusion of `recombine`: `checkDeclsPure` accepts the whole list.'
        : !w ? `The first 11 declarations are accepted. Position 11, ${nm}, has no owner. No worker has made a claim about it, so the proof stops here. Nothing follows for position 12 either, because the condition of worker 3’s claim does not hold.`
        : p == 0 ? 'Nothing comes before position 0, so the condition of worker 1’s claim holds. Its claim says that con-leche accepts declaration 0. The positions 1 to 4 follow in the same way.'
        : `The first ${p} declarations are accepted. This is the condition in the claim of worker ${w}, who owns position ${p}. So con-leche accepts ${nm} as well, and now the first ${p + 1} are accepted.`;
      return `<table class="ind"><thead><tr><th>Declaration</th><th>Owner</th><th>con-leche</th></tr></thead><tbody>${row('0–4 built in', 0, 4)}${NAMES.slice(5).map((n, j) => row(`${j + 5} <code>${n}</code>`, j + 5, j + 5)).join('')}</tbody></table><p>${rich(x)}</p>`; }});
}

// ---- the parent and its children: the loops of _start.s
{
  const LO = [0, 9, 12], MAX = '2⁶⁴ − 1', PID = {2: 18404, 1: 18405, 0: 18406};
  const run = k => { const S = [], kids = {}; let hi = MAX; const snap = (t, x, v) => S.push({t, x, v, kids: JSON.parse(JSON.stringify(kids))});
    snap('The file is parsed', 'There is one process, the parent. It has parsed the file and will make three ranges, the last one first. HI starts at 2⁶⁴ − 1, which is beyond the end of any list.', {range: '–', lo: '–', hi});
    for (let r = 2; r >= 0; r--) { const fail = k == 'nofork' && r == 1;
      kids[r] = {range: `${LO[r]} to ${hi == MAX ? 'the end' : hi - 1}`, pid: fail ? '–' : PID[r], state: fail ? 'not started' : 'running', word: ''};
      snap(`Start worker ${r + 1}`, fail ? '`clone` answers with an error, for example because the limit on processes is reached. The parent notes the error in place of a process number and goes on.'
        : `The parent chooses LO = ${LO[r]}${r ? '' : ', which is always the start of the first range'}. \`clone\` makes the child ${PID[r]}, which calls \`cl_fold\` for its range.${r ? ` Then HI becomes ${LO[r]}, so the next range ends where this one starts.` : ''}`, {range: r + 1, lo: LO[r], hi});
      hi = LO[r]; }
    const word = r => k == 'no' && r == 1 ? 256 : k == 'kill' && r == 1 ? 9 : 0; let final = 0, why = '';
    for (let r = 0; r < 3; r++) { const v = {range: r + 1, lo: '–', hi: '–'};
      if (k == 'nofork' && r == 1) { final = 125; why = 'cannot start a child process for a part of the file'; snap(`Worker ${r + 1} was never started`, 'The parent finds the error it noted. Without this child there is no answer for positions 9 to 11.', v); break; }
      const w = word(r); kids[r].state = 'ended'; kids[r].word = w;
      snap(`Wait for worker ${r + 1}`, w == 0 ? `\`wait4\` returns the process number ${PID[r]} and the status word 0. The child ended by itself with the exit status 0.` : w == 256 ? `\`wait4\` returns ${PID[r]} and the status word 256, which is 256 × 1. The child ended by itself with the exit status 1.`
        : `\`wait4\` returns ${PID[r]} and the status word 9. Its lowest byte is not 0, which means that a signal ended the child. Here it was signal 9, which Linux also uses when memory runs out.`, v);
      if (w) { final = w == 256 ? 1 : 125; why = w == 9 ? 'a child process ended without an answer: it failed, or a signal ended it' : ''; break; } }
    for (const r in kids) if (kids[r].state == 'running') kids[r].state = 'killed or ended';
    snap(final == 125 ? 'Exit with 125' : `Print “verdict ${final}” and exit`, final == 0 ? 'All three children were waited for, and every status word was 0. The answer is 0.' : `${final == 125 ? `The message is “${why}”. ` : 'The first range that is not 0 decides, and the parent does not wait for worker 3. '}Linux kills any child that is still running, because each has asked for this with \`prctl\`.`, {range: '–', lo: '–', hi: '–'});
    return S; };
  stepper({id: 'f-fork', name: 'Figure 11 (parent and children)', pickLabel: 'What happens', picks: [['yes', 'All say yes'], ['no', 'Worker 2 says no'], ['kill', 'Worker 2 is killed'], ['nofork', 'A clone fails']], count: k => run(k).length,
    draw: (k, i) => { const s = run(k)[i];
      const v = s.v.hi == '–' ? '' : `<dl class="regs"><div class="${s.v.range != '–' ? 'on' : ''}"><dt>Worker</dt><dd>${s.v.range}</dd></div><div><dt>LO</dt><dd>${s.v.lo}</dd></div><div><dt>HI</dt><dd>${s.v.hi}</dd></div></dl>`;
      return `<h4>${s.t}</h4><table class="kids"><thead><tr><th>Worker</th><th>Positions</th><th>State</th><th>Status word</th></tr></thead><tbody>${[0, 1, 2].map(r => { const c = s.kids[r]; return `<tr class="${s.v.range == r + 1 ? 'now' : ''}"><td>${r + 1}${c && c.pid != '–' ? ` (${c.pid})` : ''}</td><td>${c ? c.range : ''}</td><td>${c ? c.state : ''}</td><td>${c ? c.word : ''}</td></tr>`; }).join('')}</tbody></table>${v}<p>${rich(s.x)}</p>`; }});
}
resize(); document.fonts?.ready.then(() => sizes.forEach(f => f()));
}
