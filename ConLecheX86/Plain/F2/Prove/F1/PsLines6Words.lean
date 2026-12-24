import ConLecheX86.Plain.F2.Prove.F1.PsLines6Txt
import ConLecheX86.Plain.F2.Prove.F1.PsLines3View

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F1.PsLines2

variable [XHost]

/-- The table of names' numbers inside a call. -/
def KnCells (S : BitVec 64) : SepProp :=
  ∃∗ ks : List (BitVec 64), ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns ∧ ks[0]? ≠ some 0#64⌝ ∗ ((S + 2428928#64) ↦₆₄* ks) ∗
    X86WP.Heap.pointsToWords32 (S + 2461696#64) ns

/-- The words of the loops for lambda and arrow lines. -/
def KtCells (S : BitVec 64) : SepProp := ((S + 2425240#64) ↦₆₄* ktxt) ∗ ((S + 2425560#64) ↦₆₄ cMul) ∗ KnCells S

/-- The entry's stores of those words (the end of `ps_plain__small`). -/
def c_kt : Program := ⸨prog|
  movabsq $4189022105632443005, %rax
  movq %rax, 2425240(%r14)
  movabsq $7021797253479860861, %rax
  movq %rax, 2425248(%r14)
  movabsq $8879447468495610412, %rax
  movq %rax, 2425256(%r14)
  movabsq $5292403994137289250, %rax
  movq %rax, 2425264(%r14)
  movabsq $7306002128582960750, %rax
  movq %rax, 2425272(%r14)
  movabsq $2462380979696001382, %rax
  movq %rax, 2425280(%r14)
  movabsq $4189044075680375340, %rax
  movq %rax, 2425288(%r14)
  movabsq $4189022123868430892, %rax
  movq %rax, 2425296(%r14)
  movabsq $4189022137156379180, %rax
  movq %rax, 2425304(%r14)
  movabsq $7883870255769937518, %rax
  movq %rax, 2425312(%r14)
  movabsq $3180232282865233008, %rax
  movq %rax, 2425320(%r14)
  movabsq $7955927849807865454, %rax
  movq %rax, 2425328(%r14)
  movabsq $7163375912435151987, %rax
  movq %rax, 2425336(%r14)
  movabsq $2482725170279379053, %rax
  movq %rax, 2425344(%r14)
  movabsq $8391088163802539630, %rax
  movq %rax, 2425352(%r14)
  movabsq $7813865515740522866, %rax
  movq %rax, 2425360(%r14)
  movabsq $7071349854538394732, %rax
  movq %rax, 2425368(%r14)
  movabsq $7380917594983001705, %rax
  movq %rax, 2425376(%r14)
  movabsq $7018408550048866927, %rax
  movq %rax, 2425384(%r14)
  movabsq $8026015058879605877, %rax
  movq %rax, 2425392(%r14)
  movabsq $7813865651801039471, %rax
  movq %rax, 2425400(%r14)
  movabsq $7071262891418674025, %rax
  movq %rax, 2425408(%r14)
  movabsq $8391171928546222703, %rax
  movq %rax, 2425416(%r14)
  movabsq $8388345085396282697, %rax
  movq %rax, 2425424(%r14)
  movabsq $7598263559171744367, %rax
  movq %rax, 2425432(%r14)
  movabsq $7163375912435151971, %rax
  movq %rax, 2425440(%r14)
  movabsq $-7046029254386353131, %rax
  movq %rax, 2425560(%r14)
  movq $1, 2428928(%r14)⸩

omit [XHost] in
theorem ktRaw_split (S : BitVec 64) : memRegion (S + 2425240#64) 208 = (memRegion (S + 2425240#64) 8 ∗ memRegion (S + 2425248#64) 8 ∗ memRegion (S + 2425256#64) 8 ∗ memRegion (S + 2425264#64) 8 ∗ memRegion (S + 2425272#64) 8 ∗ memRegion (S + 2425280#64) 8 ∗ memRegion (S + 2425288#64) 8 ∗ memRegion (S + 2425296#64) 8 ∗ memRegion (S + 2425304#64) 8 ∗ memRegion (S + 2425312#64) 8 ∗ memRegion (S + 2425320#64) 8 ∗ memRegion (S + 2425328#64) 8 ∗ memRegion (S + 2425336#64) 8 ∗ memRegion (S + 2425344#64) 8 ∗ memRegion (S + 2425352#64) 8 ∗ memRegion (S + 2425360#64) 8 ∗ memRegion (S + 2425368#64) 8 ∗ memRegion (S + 2425376#64) 8 ∗ memRegion (S + 2425384#64) 8 ∗ memRegion (S + 2425392#64) 8 ∗ memRegion (S + 2425400#64) 8 ∗ memRegion (S + 2425408#64) 8 ∗ memRegion (S + 2425416#64) 8 ∗ memRegion (S + 2425424#64) 8 ∗ memRegion (S + 2425432#64) 8 ∗ memRegion (S + 2425440#64) 8) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by lia)
  rw [h _ 8 200 208 rfl (by decide), h _ 8 192 200 rfl (by decide), h _ 8 184 192 rfl (by decide), h _ 8 176 184 rfl (by decide), h _ 8 168 176 rfl (by decide), h _ 8 160 168 rfl (by decide), h _ 8 152 160 rfl (by decide), h _ 8 144 152 rfl (by decide), h _ 8 136 144 rfl (by decide), h _ 8 128 136 rfl (by decide), h _ 8 120 128 rfl (by decide), h _ 8 112 120 rfl (by decide), h _ 8 104 112 rfl (by decide), h _ 8 96 104 rfl (by decide), h _ 8 88 96 rfl (by decide), h _ 8 80 88 rfl (by decide), h _ 8 72 80 rfl (by decide), h _ 8 64 72 rfl (by decide), h _ 8 56 64 rfl (by decide), h _ 8 48 56 rfl (by decide), h _ 8 40 48 rfl (by decide), h _ 8 32 40 rfl (by decide), h _ 8 24 32 rfl (by decide), h _ 8 16 24 rfl (by decide), h _ 8 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

omit [XHost] in
theorem ktxt_cells (S : BitVec 64) : ((S + 2425240#64) ↦₆₄* ktxt) = (((S + 2425240#64) ↦₆₄ ktxt[0]) ∗ ((S + 2425248#64) ↦₆₄ ktxt[1]) ∗ ((S + 2425256#64) ↦₆₄ ktxt[2]) ∗ ((S + 2425264#64) ↦₆₄ ktxt[3]) ∗ ((S + 2425272#64) ↦₆₄ ktxt[4]) ∗ ((S + 2425280#64) ↦₆₄ ktxt[5]) ∗ ((S + 2425288#64) ↦₆₄ ktxt[6]) ∗ ((S + 2425296#64) ↦₆₄ ktxt[7]) ∗ ((S + 2425304#64) ↦₆₄ ktxt[8]) ∗ ((S + 2425312#64) ↦₆₄ ktxt[9]) ∗ ((S + 2425320#64) ↦₆₄ ktxt[10]) ∗ ((S + 2425328#64) ↦₆₄ ktxt[11]) ∗ ((S + 2425336#64) ↦₆₄ ktxt[12]) ∗ ((S + 2425344#64) ↦₆₄ ktxt[13]) ∗ ((S + 2425352#64) ↦₆₄ ktxt[14]) ∗ ((S + 2425360#64) ↦₆₄ ktxt[15]) ∗ ((S + 2425368#64) ↦₆₄ ktxt[16]) ∗ ((S + 2425376#64) ↦₆₄ ktxt[17]) ∗ ((S + 2425384#64) ↦₆₄ ktxt[18]) ∗ ((S + 2425392#64) ↦₆₄ ktxt[19]) ∗ ((S + 2425400#64) ↦₆₄ ktxt[20]) ∗ ((S + 2425408#64) ↦₆₄ ktxt[21]) ∗ ((S + 2425416#64) ↦₆₄ ktxt[22]) ∗ ((S + 2425424#64) ↦₆₄ ktxt[23]) ∗ ((S + 2425432#64) ↦₆₄ ktxt[24]) ∗ ((S + 2425440#64) ↦₆₄ ktxt[25])) := by
  simp only [ktxt, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rfl

/-- The access to a word of a stretch. -/
theorem wr_part {S : BitVec 64} {b n : Nat} (h : WrOK (S + BitVec.ofNat 64 b) n) (o m : Nat) (h1 : b ≤ o) (h2 : o + m ≤ b + n) (h3 : b + n < 2 ^ 64) :
    WrOK (S + BitVec.ofNat 64 o) m := by
  refine h.within ?_
  have e : S + BitVec.ofNat 64 o - (S + BitVec.ofNat 64 b) = BitVec.ofNat 64 (o - b) := by
    have e1 : BitVec.ofNat 64 o = BitVec.ofNat 64 b + BitVec.ofNat 64 (o - b) := by rw [BitVec.ofNat_add_ofNat]; congr 1; lia
    rw [e1, ← BitVec.add_assoc]
    generalize S + BitVec.ofNat 64 b = z
    generalize BitVec.ofNat 64 (o - b) = y
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

/-- What stands between two calls, opened under a WP judgement. -/
theorem kt_open {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S : BitVec 64} {F : SepProp}
    (h : ∀ (k0 : BitVec 64) (ks : List (BitVec 64)) (ns : List (BitVec 32)), KnTab (k0 :: ks) ns →
      wpS p Q E s (Satisfies (memRegion (S + 2425240#64) 208 ∗ memRegion (S + 2425560#64) 8 ∗ ((S + 2428928#64) ↦₆₄ k0) ∗
        ((S + 2428936#64) ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 (S + 2461696#64) ns ∗ F))) :
    wpS p Q E s (Satisfies (RdKt S ∗ F)) := by
  intro m hm
  have h1 : RdKt S ∗ F ⊢ ∃∗ ks : List (BitVec 64), ∃∗ ns : List (BitVec 32), ⌜KnTab ks ns⌝ ∗ (memRegion (S + 2425240#64) 208 ∗ memRegion (S + 2425560#64) 8 ∗
      ((S + 2428928#64) ↦₆₄* ks) ∗ X86WP.Heap.pointsToWords32 (S + 2461696#64) ns ∗ F) := by
    unfold RdKt KnRest
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun ks => sepExists_elim fun ns => entails_trans ?_ (sepExists_intro ks)
    refine entails_trans (Entails.of_eq ?_) (sepExists_intro ns)
    ac_rfl
  have hm1 := Satisfies.mono h1 hm
  obtain ⟨hh, ⟨ks, ns, hs⟩, hd⟩ := hm1
  dsimp only at hs
  rw [pure_sepConj] at hs
  obtain ⟨hT, hs⟩ := hs
  cases ks with
  | nil => exact absurd hT.lk (by simp)
  | cons k0 ks =>
    refine h k0 ks ns hT m ⟨hh, ?_, hd⟩
    rw [pointsToWords64_cons, BitVec.add_assoc, show (2428928#64 + 8#64 : BitVec 64) = 2428936#64 from rfl] at hs
    simpa only [sepConj_assoc] using hs

set_option maxHeartbeats 4000000 in
/-- **The entry's stores.** -/
theorem kt_entry {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S : BitVec 64} {F : SepProp}
    (hS : s.regs.r14.toBitVec = S)
    (a1 : WrOK (S + 2425240#64) 208) (a2 : WrOK (S + 2425560#64) 8) (a3 : WrOK (S + 2428928#64) 49152)
    (hQ : ∀ a : UInt64, wpS rest Q E { s with regs := { s.regs with rax := a } } (Satisfies (KtCells S ∗ F))) :
    wpS (c_kt ++ rest) Q E s (Satisfies (RdKt S ∗ F)) := by
  subst hS
  refine kt_open fun k0 ks ns hT => ?_
  rw [ktRaw_split]
  have a3' : WrOK (s.regs.r14.toBitVec + 2428928#64) 8 := wr_part a3 2428928 8 (by decide) (by decide) (by decide)
  have u0 := wr_part a1 2425240 8 (by decide) (by decide) (by decide)
  have u1 := wr_part a1 2425248 8 (by decide) (by decide) (by decide)
  have u2 := wr_part a1 2425256 8 (by decide) (by decide) (by decide)
  have u3 := wr_part a1 2425264 8 (by decide) (by decide) (by decide)
  have u4 := wr_part a1 2425272 8 (by decide) (by decide) (by decide)
  have u5 := wr_part a1 2425280 8 (by decide) (by decide) (by decide)
  have u6 := wr_part a1 2425288 8 (by decide) (by decide) (by decide)
  have u7 := wr_part a1 2425296 8 (by decide) (by decide) (by decide)
  have u8 := wr_part a1 2425304 8 (by decide) (by decide) (by decide)
  have u9 := wr_part a1 2425312 8 (by decide) (by decide) (by decide)
  have u10 := wr_part a1 2425320 8 (by decide) (by decide) (by decide)
  have u11 := wr_part a1 2425328 8 (by decide) (by decide) (by decide)
  have u12 := wr_part a1 2425336 8 (by decide) (by decide) (by decide)
  have u13 := wr_part a1 2425344 8 (by decide) (by decide) (by decide)
  have u14 := wr_part a1 2425352 8 (by decide) (by decide) (by decide)
  have u15 := wr_part a1 2425360 8 (by decide) (by decide) (by decide)
  have u16 := wr_part a1 2425368 8 (by decide) (by decide) (by decide)
  have u17 := wr_part a1 2425376 8 (by decide) (by decide) (by decide)
  have u18 := wr_part a1 2425384 8 (by decide) (by decide) (by decide)
  have u19 := wr_part a1 2425392 8 (by decide) (by decide) (by decide)
  have u20 := wr_part a1 2425400 8 (by decide) (by decide) (by decide)
  have u21 := wr_part a1 2425408 8 (by decide) (by decide) (by decide)
  have u22 := wr_part a1 2425416 8 (by decide) (by decide) (by decide)
  have u23 := wr_part a1 2425424 8 (by decide) (by decide) (by decide)
  have u24 := wr_part a1 2425432 8 (by decide) (by decide) (by decide)
  have u25 := wr_part a1 2425440 8 (by decide) (by decide) (by decide)
  clear a1 a3
  unfold c_kt
  simp only [List.cons_append, List.nil_append]
  xstep 55
  refine X86WP.wpS_conseq ?_ (hQ ⟨cMul⟩)
  intro m hm
  obtain ⟨hK, h0⟩ := hT.one
  have e : ((s.regs.r14.toBitVec + 2428928#64) ↦₆₄ 1#64) ∗ ((s.regs.r14.toBitVec + 2428936#64) ↦₆₄* ks) ∗
      X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 2461696#64) ns ⊢ KnCells s.regs.r14.toBitVec := by
    unfold KnCells
    refine entails_trans ?_ (sepExists_intro ((k0 :: ks).set 0 1#64))
    refine entails_trans ?_ (sepExists_intro ns)
    refine entails_trans (Entails.of_eq ?_) (pure_intro ⟨hK, h0⟩)
    rw [List.set_cons_zero, pointsToWords64_cons, BitVec.add_assoc, sepConj_assoc]
    rfl
  unfold KtCells
  rw [ktxt_cells]
  refine Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right e))) ?_
  simp only [ktxt, List.getElem_cons_zero, List.getElem_cons_succ]
  xsep hm

/-- **A return**: what stands between two calls. -/
theorem kt_raw (S : BitVec 64) : KtCells S ⊢ RdKt S := by
  unfold KtCells RdKt
  rw [ktxt_cells, ktRaw_split]
  refine sepConj_mono ?_ (sepConj_mono (pointsTo64_memRegion _ _) ?_)
  · exact (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))))))))))))))))))))
  · unfold KnCells KnRest
    refine sepExists_elim fun ks => sepExists_elim fun ns => pure_elim fun h => ?_
    refine entails_trans ?_ (sepExists_intro ks)
    refine entails_trans ?_ (sepExists_intro ns)
    exact pure_intro h.1

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
