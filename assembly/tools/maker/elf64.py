"""elf64.py: a small reader of ELF64 little-endian files (sections, segments, symbols, relocations).

Used by the maker (mkbin.py). A tool, not part of any binary; nothing it says is proved.
"""
import struct

SHT_PROGBITS, SHT_SYMTAB, SHT_STRTAB, SHT_RELA, SHT_NOBITS, SHT_REL = 1, 2, 3, 4, 8, 9
SHT_DYNAMIC, SHT_DYNSYM = 6, 11
SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR = 1, 2, 4
STT_NAMES = {0: "NOTYPE", 1: "OBJECT", 2: "FUNC", 3: "SECTION", 4: "FILE"}
STB_NAMES = {0: "LOCAL", 1: "GLOBAL", 2: "WEAK"}
PT_LOAD, PT_DYNAMIC, PT_INTERP = 1, 2, 3
PF_X, PF_W, PF_R = 1, 2, 4
SHN_UNDEF, SHN_ABS = 0, 0xfff1

# x86-64 relocation types (System V ABI, AMD64 supplement)
R_X86_64 = {0: "NONE", 1: "64", 2: "PC32", 4: "PLT32", 9: "GOTPCREL", 10: "32", 11: "32S",
            41: "GOTPCRELX", 42: "REX_GOTPCRELX"}


class Section:
    pass


class Symbol:
    pass


class Elf:
    def __init__(self, data, symbols=True):
        self.data = data
        if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
            raise ValueError("not an ELF64 little-endian file")
        (self.e_type, self.e_machine, _v, self.e_entry, self.e_phoff, self.e_shoff, _f, _eh,
         self.e_phentsize, self.e_phnum, self.e_shentsize, self.e_shnum, self.e_shstrndx) = struct.unpack_from(
            "<HHIQQQIHHHHHH", data, 16)
        self.sections = []
        for i in range(self.e_shnum):
            s = Section()
            s.index = i
            (s.name_off, s.type, s.flags, s.addr, s.offset, s.size, s.link, s.info, s.align,
             s.entsize) = struct.unpack_from("<IIQQQQIIQQ", data, self.e_shoff + i * self.e_shentsize)
            self.sections.append(s)
        shstr = self.sections[self.e_shstrndx]
        for s in self.sections:
            s.name = self._str(shstr.offset, s.name_off)
        self.segments = []
        for i in range(self.e_phnum):
            p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from(
                "<IIQQQQQQ", data, self.e_phoff + i * self.e_phentsize)
            self.segments.append(dict(type=p_type, flags=p_flags, offset=p_offset, vaddr=p_vaddr,
                                      filesz=p_filesz, memsz=p_memsz, align=p_align))
        self.symbols = []
        for s in self.sections:
            if s.type == SHT_SYMTAB and symbols:
                strtab = self.sections[s.link]
                for j in range(s.size // 24):
                    y = Symbol()
                    y.index = j
                    (y.name_off, info, y.other, y.shndx, y.value, y.size) = struct.unpack_from(
                        "<IBBHQQ", data, s.offset + j * 24)
                    y.name = self._str(strtab.offset, y.name_off)
                    y.type = STT_NAMES.get(info & 15, str(info & 15))
                    y.bind = STB_NAMES.get(info >> 4, str(info >> 4))
                    self.symbols.append(y)
                self.symtab = s

    def _str(self, base, off):
        end = self.data.index(b"\0", base + off)
        return self.data[base + off:end].decode()

    def section(self, name):
        for s in self.sections:
            if s.name == name:
                return s
        return None

    def bytes_of(self, s):
        if s.type == SHT_NOBITS:
            return b"\0" * s.size
        return self.data[s.offset:s.offset + s.size]

    def relocations(self, target):
        """RELA entries that apply to section `target`: list of (offset, type, symbol, addend)."""
        out = []
        for s in self.sections:
            if s.type == SHT_RELA and s.info == target.index and s.link == self.symtab.index:
                for j in range(s.size // 24):
                    off, info, addend = struct.unpack_from("<QQq", self.data, s.offset + j * 24)
                    out.append((off, info & 0xffffffff, self.symbols[info >> 32], addend))
            elif s.type == SHT_REL and s.info == target.index:
                raise ValueError("REL relocations are not expected on x86-64")
        return out

    def segment_of(self, addr, size=1):
        """The PT_LOAD segments whose memory range meets [addr, addr+size)."""
        return [g for g in self.segments if g["type"] == PT_LOAD
                and g["vaddr"] < addr + size and addr < g["vaddr"] + g["memsz"]]
