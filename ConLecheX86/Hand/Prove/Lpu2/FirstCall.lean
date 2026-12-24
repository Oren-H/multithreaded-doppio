import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Prove.Lpu2.TopMem
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.Prove.F9.LpLift

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind entails_of_eq)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN)
open ConLecheX86.Hand.Prove.Lpu (tOff tWords RCells)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Acc)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

/-- The image of what a call may change. -/
structure HImg where
  g : BitVec 32
  aws : List (BitVec 64)
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)
  q : FrLater.Img

/-- The image at the call. -/
def TArgs2.img (x : TArgs2) : HImg := ⟨x.n.gen, x.n.aws, x.D, x.dw, x.ws, x.D2, x.dw2, x.ws2, x.q⟩

/-- The cells at an image. -/
def HCells (x : TArgs2) (S B L : BitVec 64) (i : HImg) (rsp : BitVec 64) : SepProp := TCells2 x.n S B L i.g i.aws i.D i.dw i.ws i.D2 i.dw2 i.ws2 i.q rsp

/-- What an image behind a call keeps of the call's. -/
def HOK (x : TArgs2) (i : HImg) : Prop :=
  (i.aws.length = aWords ∧ StampsLe i.g i.aws ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws i.g i.aws) ∧
    x.D <+: i.D ∧ x.D2 <+: i.D2 ∧ RInv x.n.st i.D i.dw i.ws ∧ RInv2 x.n.st i.D i.D2 i.dw2 i.ws2 ∧ FrLater.Holds x.n.st i.q

variable [XHost]

omit [XHost] in
/-- The call's own image. -/
theorem HOK.refl {x : TArgs2} {S : BitVec 64} (hl : x.n.aws.length = aWords) (hs : StampsLe x.n.gen x.n.aws) (h : TArgsOK2 x S) : HOK x x.img :=
  ⟨⟨hl, hs, fun k _ _ => LiveFrom.refl k _ _⟩, List.prefix_refl _, List.prefix_refl _, h.1, h.2.2.1, h.2.2.2.2.2⟩

omit [XHost] in
/-- What a call leaves, as an image. -/
theorem post2_elim {x : TArgs2} {S B L rsp : BitVec 64} {F : SepProp} {m : Mem 64} (h : m ⊨ TPost2 x S B L rsp ∗ F) : ∃ i, HOK x i ∧ m ⊨ HCells x S B L i rsp ∗ F := by
  obtain ⟨hh, h1, h2⟩ := h
  simp only [TPost2, sepExists_sepConj] at h1
  obtain ⟨g, a, D, dw, ws, D2, dw2, ws2, q, h1⟩ := h1
  dsimp only at h1
  rw [sepConj_assoc, pure_sepConj] at h1
  exact ⟨⟨g, a, D, dw, ws, D2, dw2, ws2, q⟩, h1.1, hh, h1.2, h2⟩

/-- **The call rule of `names_first`.** -/
theorem wpS_callFirst {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : firstC.Meets 0 f) (x : TArgs2) (S B L e : BitVec 64)
    (hmem : P ⊢ HCells x S B L x.img s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B) (hdi : s.regs.rdi.toBitVec = L) (hsi : s.regs.rsi.toBitVec = e)
    (hwf : x.n.st.WF2) (har : ArenaOK2 x.n.st x.n.us) (hve : (x.n.st.viewE? e.toNat).isSome) (hps : PsOK x.n.pv) (hal : x.n.aws.length = aWords) (hst : StampsLe x.n.gen x.n.aws)
    (hlo : x.n.lo.toNat + 32 ≤ x.n.lim.toNat) (hA : x.n.A.toNat + 8 * aWords ≤ 2 ^ 64) (hok : TArgsOK2 x S)
    (hrB : RdOK B (4 * x.n.us.length)) (hrP : RdOK L (4 * x.n.pv.length)) (hrL : RdOK (S + 56#64) 8) (hwG : WrOK (S + 532#64) 4) (hr928 : RdOK (S + 928#64) 8)
    (hwA : WrOK x.n.A (8 * aWords)) (hwR : WrOK (S + rOff) 260) (hwT : WrOK (S + rOff + tOff) (8 * tWords)) (hwD2 : WrOK (S + rOff + d2Off) 260)
    (hwS : WrOK (S + rOff + sOff) (8 * sWords)) (hwQ : FrLater.Acc S x.q)
    (hneed : x.n.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (r : Option Bool) (i : HImg), FirstSays x.n.st (names x.n.pv) e.toNat r → s'.regs.rax.toBitVec.toNat = firstW r → HOK x i →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (HCells x S B L i s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  subst h14 h15 hdi hsi
  have hsp := ConLecheX86.Prove.F9.Lp.callEntry_rsp' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit := split_call0 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)
  refine wpS_callR' htgt hc (x := x) (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (TCells2 x.n s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rdi.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [HCells, TArgs2.img, TCells2, TCells, NCells]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨hwf, har, hve, hps, hal, hst, hlo, hA, ?_⟩, hok, ?_⟩
    · show x.n.lo.toNat + 32 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp, hsub]; omega
    · show x.n.lo.toNat + 64 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp, hsub]; omega
  ·
    intro s' hres mm hmm
    obtain ⟨r, hr, hrax⟩ := hres
    replace hmm : mm ⊨ TPost2 x s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rdi.toBitVec (callEntry s 0).noMem.regs.rsp.toBitVec ∗ (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ F) :=
      SepProp.Satisfies.mono (entails_of_eq (by rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm (memRegion _ 8)]; rfl)) hmm
    obtain ⟨i, hi, hm⟩ := post2_elim hmm
    refine hret s' r i hr hrax hi mm (SepProp.Satisfies.mono ?_ hm)
    rw [hsp]
    simp only [HCells, TCells2, TCells, NCells]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg.1 hg.2 hm'
  ·
    refine ⟨⟨hrB, hrP, hrL, hwG, hr928, hwA, ?_⟩, hwR, hwT, hwD2, hwS, hwQ⟩
    show StackArea x.n.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by omega)

end ConLecheX86.Hand.Prove.Lpu2.Top
