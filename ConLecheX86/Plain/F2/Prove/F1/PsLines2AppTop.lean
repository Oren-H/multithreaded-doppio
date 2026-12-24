import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppStep
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Heap.FieldBytes

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.F2.Prove.Store.MkApp (hdr3_fold hdrApp5_ok hdrApp5_fvr hdrApp5)

variable {V : Tables2} {W : RestView} [XHost]

/-- The node's stores. -/
def c_top : Program := ⸨prog|
  movl %edi, 4(%r15,%rax,4)
  movl %esi, 8(%r15,%rax,4)
  movl 0(%r15,%rdi,4), %edi
  movl 0(%r15,%rsi,4), %esi
  movl %edi, %ecx
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %r11d
  cmpl %esi, %edi
  cmovbl %esi, %r11d
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %r11w
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)⸩

set_option maxHeartbeats 4000000 in
theorem top_wpS' {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.rdi.toBitVec.toNat = f)
    (hsi : s.regs.rsi.toBitVec.toNat = a) (hax : s.regs.rax.toBitVec.toNat = img.top) (htop : max f a + 3 = img.top)
    (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkApp2 f a = some (img.top, st') → StoreImgOK2 st' (newImg2 img f a w) →
      s'.regs.rax = s.regs.rax → s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r10 = s.regs.r10 →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
      s'.zmms = s.zmms → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 → wpS rest Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec (newImg2 img f a w) ∗ Fr))) :
    wpS (c_top ++ rest) Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ Fr)) := by
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlimw : img.limit = img.us.length := hok.limit.trans hok.arena.len.symm
  have hpow : img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hl := hok.tapp.limit_lt
  have htop3 : img.top + 3 ≤ img.us.length := by omega
  have hTW : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (4 * (img.us.length - img.top)) := hwP.2.unit hax hok.floor (by omega) hws
  have hTW4 : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 4#64) 4 := WrOK.sub hTW 4 4 (by omega)
  have hTW8 : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64) 4 := WrOK.sub hTW 8 4 (by omega)
  have hTW0 : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) 4 := wr_less hTW (by omega)
  have hroom' : st.top + 3 ≤ st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
  have hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 img.top := by
    apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
  obtain ⟨st', hmk, hok'⟩ := hok.new_app hfd had htop hroom' (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
  unfold c_top
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2, HotCells]
  have hg : ∀ (y : Nat) (u v : BitVec 32), y < img.top → ((img.us.set (s.regs.rax.toBitVec.toNat + 1) u).set (s.regs.rax.toBitVec.toNat + 2) v).getD y 0#32 =
      img.us.getD y 0#32 := by
    intro y u v hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  xstep 4
  rw [hg _ _ _ (by omega), hg _ _ _ (by omega), hdi, hsi]
  have hfw32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 f := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  have haw32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hsi, BitVec.toNat_ofNat]
  rw [hfw32, haw32, hax]
  generalize hHf : img.us.getD f 0#32 = Hf
  generalize hHa : img.us.getD a 0#32 = Ha
  xstep 15
  refine X86WP.wpS_conseq ?_ (hQ st' (hdrApp5 (img.us.getD f 0) (img.us.getD a 0)) _ (by rw [hmk, hok.top]) hok' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro m hm
  rw [hdr3_fold, hax] at hm
  subst hHf; subst hHa
  show m ⊨ _
  rw [BitVec.ofNat_add_ofNat] at hm
  have hus : (((img.us.set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a)).set img.top (hdrApp5 (img.us.getD f 0#32) (img.us.getD a 0#32))) =
      ((img.us.set img.top (hdrApp5 (img.us.getD f 0#32) (img.us.getD a 0#32))).set (img.top + 1) (BitVec.ofNat 32 f)).set (img.top + 2) (BitVec.ofNat 32 a) := by
    rw [List.set_comm _ _ (by omega : img.top + 2 ≠ img.top), List.set_comm _ _ (by omega : img.top + 1 ≠ img.top)]
  rw [hus] at hm
  simp only [StoreCells2, HotCellsApp2, newImg2]
  xsep hm

theorem top_wpS {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.rdi.toBitVec.toNat = f)
    (hsi : s.regs.rsi.toBitVec.toNat = a) (hax : s.regs.rax.toBitVec.toNat = img.top) (htop : max f a + 3 = img.top)
    (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkApp2 f a = some (img.top, st') → StoreImgOK2 st' (newImg2 img f a w) →
      s'.regs.rax = s.regs.rax → s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r10 = s.regs.r10 →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
      s'.zmms = s.zmms → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 → wpS [] Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec (newImg2 img f a w) ∗ Fr))) :
    wpS c_top Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ Fr)) := by
  rw [← List.append_nil c_top]
  exact top_wpS' hok hfd had hdi hsi hax htop hroom hacc hQ

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
