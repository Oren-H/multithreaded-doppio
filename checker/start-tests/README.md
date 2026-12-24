# checker/start-tests: does Linux do what the theorem takes as given?

The theorem about `checker/bin/doppio` follows the program from its start to its exit. One of the things it has to take
as given (the main page lists them) is what Linux does when the program asks it for something. The program asks in six
ways only: open a file (`openat`), read it (`read`), get memory (`mmap`), advise on memory (`madvise`), print (`write`),
exit (`exit_group`). `Doppio/Start/Os.lean` writes down what each of them may do.

A proof cannot look at Linux, so these tests do. They run the program on a real kernel, thousands of times, watch its
calls and compare them with that text. For the program in this repository none of the runs failed. That is evidence, not
a proof: it speaks of the runs that were made. If one had failed, the theorem would still be true, but it would speak of
a Linux that is not the one you use.

The code that makes these calls is the start code (`checker/start/`), the part of the program that runs first: it
reads the command line, reads FILE into memory, calls the checker and exits with its answer.

## Run the tests

From the top of the repository, after a `lake build` (it fetches con-leche, the checker written in Lean that `doppio`
follows; its small test files are used here):

    bash checker/start-tests/build.sh /tmp/doppio-tools
    bash checker/start-tests/all.sh checker/bin/doppio /tmp/doppio-tools .lake/packages/con-leche/tests/e2e /tmp/doppio-out

The two folders in `/tmp` must not exist yet. It ends with `all: PASS`. It needs gcc, for two small helper
programs that are no part of `doppio`, and Python 3. `SEED=2` in front of the second command chooses other random cases.
A fifth argument, a command with `{}` in the place of the file, names another checker whose answers have to be the same.

## What is tried

| Group | What |
|---|---|
| `answers` | every test file: the program has read exactly the bytes of the file |
| `kinds` | FILE is not an ordinary file: a pipe, the standard input, a device, a directory, a link, a socket, a file of `/proc`, a file that may not be read |
| `short` | `read` hands over the file in small pieces, cut at random |
| `replace` | FILE is replaced, extended, cut or rewritten while the program runs |
| `errors` | a call fails, or there is too little memory: the run ends with 125, "nothing checked"; where only the advice on large pages or the printing fails, the answer stays |
| `sizes` | FILE is one byte smaller than the memory for it, as large, or larger: it is read as a whole, or the run ends with 125 |
| `cmdline` | generated command lines, right and wrong ones: the exit status, the message and the file that is opened |
| `entry` | program names and environments of many lengths, an empty argument list |
| `filter` | a filter answers in the place of Linux (see below) |

In the groups `kinds`, `short`, `replace` and `entry`, the bytes that the program read are also written to an ordinary
file, and the program has to give the same answer on it.

## When something else answers in the place of Linux

The theorem holds when Linux itself answers the calls and nobody else writes into the memory of the program: that is
so when you start `doppio` in the ordinary way. It is not so under a filter, a tracer or a debugger that makes up
answers. Example: a filter says "end of the file" before anything was read. Then `doppio` sees an empty file and
accepts it: an empty file declares nothing, so nothing in it is wrong, but FILE was not looked at. The group `filter`
passes when this happens. (The tests watch the program with a tracer too; where it changes an answer, it gives one
that Linux may give as well.)

This takes nothing from the guarantee for a file that you check yourself: whoever can put such a thing around `doppio`
could as well run another program in its place.
