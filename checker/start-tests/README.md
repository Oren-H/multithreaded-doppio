# checker/start-tests: the start code against Linux

    bash checker/start-tests/build.sh <new tools folder>
    bash checker/start-tests/all.sh <binary> <tools folder> <exports folder> <new out folder> ['<other binary> {}']

`<exports folder>`: small export files, for example `tests/e2e` of con-leche. `<other binary>`: a command that runs
the same checker text under another start; its exit status is compared on every export. The whole takes about a
minute. The inputs that the tests make stay in the out folder, with one table `results.tsv` per process.

`trace.c` runs the binary under ptrace and compares every system call with the contract that the theorem assumes
(`Leap/Start/Os.lean`) and with the sequence in `checker/start/README.md`: the arguments of each call, the registers
it keeps, that new pages were not mapped before and hold zeros, that `read` leaves the bytes before its buffer
alone, that giving the input back leaves the work region alone, that no byte of the stack changes but the eight
below `rsp`. It can also cut reads short, make a chosen call fail and run a command between two calls.
`filter.c` starts a program under a filter that answers one system call with 0. Both are test programs in C.

| Group of `run.py` | What |
|---|---|
| `answers` | every export: the bytes read are the file's; the exit status is that of the other binary |
| `kinds` | FILE is a pipe, a FIFO, the standard input, a file of `/proc` or `/sys`, a device with and without an end, a directory, a link, a socket, a moved file, a memory file, a file that cannot be read; the standard descriptors are closed |
| `short` | reads cut at random; writers that deliver in pieces |
| `replace` | FILE is renamed over, appended to, cut or rewritten at chosen places of the run, and by a process that writes all the time |
| `errors` | each call fails, `read` at its first, second, third and fifth call with seven error numbers; too little address space |
| `sizes` | an input one byte smaller than its memory, as large, larger, with an accepted beginning and a rejected end; inputs larger than one `read` can give |
| `cmdline` | about 6,000 command lines: the exit status, the message, the name opened and N, against the definition of the command line (`command_line` in `run.py`); FILE against the definition `fileArg` of the Lean text |
| `entry` | environments and names of 170 lengths; a large environment; an empty argument vector |
| `filter` | a launcher that answers calls in the kernel's place: what the theorem's stated premise excludes |

In every run that ends with 0 to 3 (`filter` apart) the bytes that `read` gave are written to a regular file, and
the same binary must give the same status on it. So on no kind of FILE does the process accept bytes that it does
not accept as a regular file.
