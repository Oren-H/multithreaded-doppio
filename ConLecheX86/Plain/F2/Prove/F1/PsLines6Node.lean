import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppTop
import ConLecheX86.F2.Prove.Store.MkLamNew
import ConLecheX86.F2.Prove.Store.MkPiNew

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.F2.Prove.Store.MkApp (hdr3_fold hdrApp5_ok hdrApp5_fvr hdrApp5)

variable [XHost]

omit [XHost] in
/-- A node lies below the arena's top. -/
theorem kid_top {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) : h + 3 ≤ img.top := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.top
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := two_le_words ent.node; omega
  simp only [Handle] at h1
  omega

/-- The stores of an application behind `r11`. -/
def c_mk : Program := ⸨prog|
  movl %edi, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)⸩

set_option maxHeartbeats 4000000 in
theorem mk_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a t0 : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.rdi.toBitVec.toNat = f)
    (hsi : s.regs.rsi.toBitVec.toNat = a) (h11 : s.regs.r11.toBitVec.toNat + 3 = img.top) (htop : max f a + 3 = img.top)
    (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkApp2 f a = some (img.top, st') → StoreImgOK2 st' (newImg2 img f a w) →
      s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.zmms = s.zmms →
      wpS rest Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { newImg2 img f a w with top := t0 } ∗ Fr))) :
    wpS (c_mk ++ rest) Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { img with top := t0 } ∗ Fr)) := by
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlimw : img.limit = img.us.length := hok.limit.trans hok.arena.len.symm
  have hpow : img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hl := hok.tapp.limit_lt
  have htop3 : img.top + 3 ≤ img.us.length := by omega
  have hTa : ∀ o, 12 ≤ o → o + 4 ≤ 24 → WrOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec * 4#64 + BitVec.ofNat 64 o) 4 := fun o h1 h2 => by
    rw [unit_adr (g := s.regs.r11.toBitVec.toNat) rfl]; exact hwP.2.at (by have := hok.floor; omega) (by omega) hws
  have hT12 := hTa 12 (by decide) (by decide)
  have hT16 := hTa 16 (by decide) (by decide)
  have hT20 := hTa 20 (by decide) (by decide)
  clear hTa
  have hroom' : st.top + 3 ≤ st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.new_app hfd had htop hroom' (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
  unfold c_mk
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2]
  obtain ⟨T, hT⟩ : ∃ T, s.regs.r11.toBitVec.toNat = T := ⟨_, rfl⟩
  have hT3 : img.top = T + 3 := by omega
  have hg : ∀ (y : Nat) (u v : BitVec 32), y < img.top → ((img.us.set (T + 4) u).set (T + 5) v).getD y 0#32 = img.us.getD y 0#32 := by
    intro y u v hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  xstep 5
  rw [hT, hdi, hsi]
  simp only [hg _ _ _ (show f < img.top by omega), hg _ _ _ (show a < img.top by omega)]
  have hfw32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 f := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  have haw32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hsi, BitVec.toNat_ofNat]
  rw [hfw32, haw32]
  xstep 13
  refine X86WP.wpS_conseq ?_ (hQ st' (hdrApp5 (img.us.getD f 0) (img.us.getD a 0)) _ (by rw [hmk, hok.top]) hok' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro m hm
  rw [hT] at hm
  rw [hdr3_fold] at hm
  have hus : ((img.us.set (T + 4) (BitVec.ofNat 32 f)).set (T + 5) (BitVec.ofNat 32 a)).set (T + 3) (hdrApp5 (img.us.getD f 0#32) (img.us.getD a 0#32)) =
      ((img.us.set img.top (hdrApp5 (img.us.getD f 0#32) (img.us.getD a 0#32))).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a) := by
    rw [hT3, List.set_comm _ _ (by omega : T + 5 ≠ T + 3), List.set_comm _ _ (by omega : T + 4 ≠ T + 3)]
  rw [hus] at hm
  simp only [StoreCells2, HotCellsApp2, newImg2]
  xsep hm

/-- The stores of a lambda behind `r11`, its body. -/
def c_lmL : Program := ⸨prog|
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 6(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)⸩

set_option maxHeartbeats 4000000 in
theorem lmL_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a t0 : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.rdi.toBitVec.toNat = f)
    (h11 : s.regs.r11.toBitVec.toNat = a) (htop : a + 3 = img.top) (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkLam2 f a = some (img.top, st') → StoreImgOK2 st' (newImgBin2 .lam img f a w) →
      s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.zmms = s.zmms →
      wpS rest Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { newImgBin2 .lam img f a w with top := t0 } ∗ Fr))) :
    wpS (c_lmL ++ rest) Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { img with top := t0 } ∗ Fr)) := by
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlimw : img.limit = img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : img.top + 3 ≤ img.us.length := by omega
  have hTa : ∀ o, 12 ≤ o → o + 4 ≤ 24 → WrOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec * 4#64 + BitVec.ofNat 64 o) 4 := fun o h1 h2 => by
    rw [unit_adr (g := s.regs.r11.toBitVec.toNat) rfl]; exact hwP.2.at (by have := hok.floor; omega) (by omega) hws
  have hT12 := hTa 12 (by decide) (by decide)
  have hT16 := hTa 16 (by decide) (by decide)
  have hT20 := hTa 20 (by decide) (by decide)
  clear hTa
  have hroom' : st.top + 3 ≤ st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
  have hfa : f ≤ a := by have := kid_top hok hfd; omega
  obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.new_bin .lam (by decide) hok hfd had (by omega) hroom' (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_ok hok.arena hfd had)
    (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_fvr _ _ _)
  unfold c_lmL
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2]
  have hg : ∀ (y : Nat) (u v : BitVec 32), y < img.top → ((img.us.set (a + 4) u).set (a + 5) v).getD y 0#32 = img.us.getD y 0#32 := by
    intro y u v hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  xstep 4
  rw [h11, hdi]
  simp only [hg _ _ _ (show f < img.top by omega), hg _ _ _ (show a < img.top by omega)]
  have hfw32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 f := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  have haw32 : BitVec.setWidth 32 s.regs.r11.toBitVec = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h11, BitVec.toNat_ofNat]
  rw [hfw32, haw32]
  generalize hHf : img.us.getD f 0#32 = Hf
  generalize hHa : img.us.getD a 0#32 = Ha
  xstep 16
  refine X86WP.wpS_conseq ?_ (hQ st' (ConLecheX86.Hand.F2.HdrBin5.hdrBin5 (BitVec.ofNat 32 6) (img.us.getD f 0) (img.us.getD a 0)) _ (by rw [hok.top]; exact hmk) hok'
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro m hm
  rw [h11, MkLam.lea_sub32, MkLam.rng3_eq, MkLam.hdrL3_fold 6 (by decide)] at hm
  subst hHf; subst hHa
  have hus : ∀ w : BitVec 32, ((img.us.set (a + 4) (BitVec.ofNat 32 f)).set (a + 5) (BitVec.ofNat 32 a)).set (a + 3) w =
      ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a) := fun w => by
    rw [← htop, List.set_comm _ _ (by omega : a + 5 ≠ a + 3), List.set_comm _ _ (by omega : a + 4 ≠ a + 3)]
  rw [hus] at hm
  simp only [StoreCells2, HotCellsApp2, newImgBin2, Bin.setTbl2, Bin.tbl2]
  xsep hm

/-- The stores of an arrow behind `r11`, its body. -/
def c_lmP : Program := ⸨prog|
  movl %edi, 16(%r15,%r11,4)
  movl %r11d, 20(%r15,%r11,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%r11,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  leal -65536(%rsi), %eax
  cmpl $4294836224, %eax
  cmovael %esi, %eax
  cmpl %edi, %eax
  cmovbl %edi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 7(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 12(%r15,%r11,4)⸩

set_option maxHeartbeats 4000000 in
theorem lmP_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a t0 : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.rdi.toBitVec.toNat = f)
    (h11 : s.regs.r11.toBitVec.toNat = a) (htop : a + 3 = img.top) (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkForallE2 f a = some (img.top, st') → StoreImgOK2 st' (newImgBin2 .pi img f a w) →
      s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.zmms = s.zmms →
      wpS rest Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { newImgBin2 .pi img f a w with top := t0 } ∗ Fr))) :
    wpS (c_lmP ++ rest) Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { img with top := t0 } ∗ Fr)) := by
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlimw : img.limit = img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : img.top + 3 ≤ img.us.length := by omega
  have hTa : ∀ o, 12 ≤ o → o + 4 ≤ 24 → WrOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec * 4#64 + BitVec.ofNat 64 o) 4 := fun o h1 h2 => by
    rw [unit_adr (g := s.regs.r11.toBitVec.toNat) rfl]; exact hwP.2.at (by have := hok.floor; omega) (by omega) hws
  have hT12 := hTa 12 (by decide) (by decide)
  have hT16 := hTa 16 (by decide) (by decide)
  have hT20 := hTa 20 (by decide) (by decide)
  clear hTa
  have hroom' : st.top + 3 ≤ st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
  have hfa : f ≤ a := by have := kid_top hok hfd; omega
  obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.new_bin .pi (by decide) hok hfd had (by omega) hroom' (ConLecheX86.Hand.F2.HdrBin5.hdrPi5_ok hok.arena hfd had)
    (ConLecheX86.Hand.F2.HdrBin5.hdrPi5_fvr _ _ _)
  unfold c_lmP
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2]
  have hg : ∀ (y : Nat) (u v : BitVec 32), y < img.top → ((img.us.set (a + 4) u).set (a + 5) v).getD y 0#32 = img.us.getD y 0#32 := by
    intro y u v hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  xstep 4
  rw [h11, hdi]
  simp only [hg _ _ _ (show f < img.top by omega), hg _ _ _ (show a < img.top by omega)]
  have hfw32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 f := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  have haw32 : BitVec.setWidth 32 s.regs.r11.toBitVec = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h11, BitVec.toNat_ofNat]
  rw [hfw32, haw32]
  generalize hHf : img.us.getD f 0#32 = Hf
  generalize hHa : img.us.getD a 0#32 = Ha
  xstep 16
  refine X86WP.wpS_conseq ?_ (hQ st' (ConLecheX86.Hand.F2.HdrBin5.hdrBin5 (BitVec.ofNat 32 7) (img.us.getD f 0) (img.us.getD a 0)) _ (by rw [hok.top]; exact hmk) hok'
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro m hm
  rw [h11, MkPi.lea_sub32, MkPi.rng3_eq, MkPi.hdrL3_fold 7 (by decide)] at hm
  subst hHf; subst hHa
  have hus : ∀ w : BitVec 32, ((img.us.set (a + 4) (BitVec.ofNat 32 f)).set (a + 5) (BitVec.ofNat 32 a)).set (a + 3) w =
      ((img.us.set img.top w).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a) := fun w => by
    rw [← htop, List.set_comm _ _ (by omega : a + 5 ≠ a + 3), List.set_comm _ _ (by omega : a + 4 ≠ a + 3)]
  rw [hus] at hm
  simp only [StoreCells2, HotCellsApp2, newImgBin2, Bin.setTbl2, Bin.tbl2]
  xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
