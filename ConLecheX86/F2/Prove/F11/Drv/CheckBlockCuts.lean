import ConLecheX86.Prove.F11.Drv.CheckBlockShape
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.LendContract
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)

/-! ## Memory helpers (no host) -/

section MemHelpers

/-- The stack area at the frame of seven words below `r`. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have e56 : r - BitVec.ofNat 64 56 = r - 56#64 := rfl
  have hs : ∀ (b : BitVec 64) (n : Nat), n + 8 ≤ 2 ^ 64 →
      memRegion b (8 + n) = memRegion b 8 ∗ memRegion (b + 8#64) n := fun b n hn => by
    rw [memRegion_split b 8 n (by lia)]
  rw [e56, show (56 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + 8))))) from rfl, hs _ _ (by lia), hs _ _ (by lia),
    hs _ _ (by lia), hs _ _ (by lia), hs _ _ (by lia), hs _ _ (by lia)]
  have e1 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

theorem getD_take_drop (l : List (BitVec 64)) (n j L : Nat) (h : j < L) :
    ((l.drop n).take L).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_drop]

/-- A list of 32-bit cells is owned bytes. -/
theorem w32_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp at h; lia)]
    refine sepConj_mono ?_ (ih (a + 4#64) (by simp at h; lia))
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e]
    have := pointsToBytes_memRegion a (bytesW .W32 v)
    rwa [bytesW_length] at this

/-- Owned bytes after owned bytes (as `junk_join`, at sizes). -/
theorem region_join (a : BitVec 64) (i j : Nat) (h : i + j ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j = memRegion a (i + j) :=
  (memRegion_split a i j h).symm

/-! ### `NoRO`, `Lends`, `ROPlain` of the atoms -/

theorem lends_words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (ConLecheX86.Prove.F9.pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

end MemHelpers

syntax "cbdrop " term : tactic
macro_rules
  | `(tactic| cbdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section Wp

variable [XHost]

theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem wpS_sat {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : ∀ m : Mem 64, m ⊨ P → m ⊨ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun m hm => he m hm) h

theorem wpS_pure_l {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hh1, hh2⟩ := hm
  rw [pure_sepConj] at hh1
  exact h hh1.1 m ⟨hh, hh1.2, hh2⟩

theorem wpS_sat_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp}
    (h : ∀ v, wpS p Q E s (SepProp.Satisfies (P v))) : wpS p Q E s (SepProp.Satisfies (∃∗ v, P v)) := by
  intro m hm
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := hm
  exact h v m ⟨hh, hv, hk⟩

/-- The access fact of a record of the chunks. -/
theorem roAcc_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by lia)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

/-! ## The call of `ib_name_nodup` with its list lent read-only -/

/-- `nameNodupC` with the list `Own`ed (`↦₃₂*`) by the caller and lent read-only (`X86WP.Heap.meets_lend`). -/
theorem nnLend {f : Int64} (hc : nameNodupC.Meets 0 f) :
    (X86WP.Heap.lendC nameNodupC (fun (x : NArgs) _ => X86WP.Heap.pointsToWords32 x.p x.vs)
      (fun (x : NArgs) t => StackMem x.lo t) (fun (x : NArgs) t _ => StackMem x.lo t)).Meets 0 f :=
  X86WP.Heap.meets_lend hc _ (fun (x : NArgs) _ => ConLecheX86.Prove.F9.pointsToWords32RO x.p x.vs) _ _
    (fun x _ => lends_words32 x.p x.vs) (fun _ _ => SepProp.entails_refl _)
    (fun x t s => by
      show (ConLecheX86.Prove.F9.pointsToWords32RO x.p x.vs ∗ StackMem x.lo t) ⊢ StackMem x.lo t ∗ anyHeap
      rw [sepConj_comm]
      exact sepConj_mono_right (entails_anyHeap _))
    (fun x t _ => SepProp.NoRO.memRegion _ _)

/-- **The call rule of `ib_name_nodup`** at a caller that owns the list `A ↦₃₂* vs`. -/
theorem wpS_callNN {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : nameNodupC.Meets 0 f) (A : BitVec 64) (vs : List (BitVec 32)) (lo : BitVec 64)
    (hmem : P ⊢ X86WP.Heap.pointsToWords32 A vs ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ F))
    (hrdi : s.regs.rdi.toBitVec = A) (hrsi : s.regs.rsi.toBitVec.toNat = vs.length) (hlen : vs.length < 2 ^ 60)
    (hlo : lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat) (hacc : RdOK A (4 * vs.length))
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ s' : MachineData,
      (afterCall s s').regs.rax.toBitVec.toNat = (nameNodup (vs.map BitVec.toNat)).toNat →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (X86WP.Heap.pointsToWords32 A vs ∗
        (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt (nnLend hc) (x := ⟨A, vs, lo⟩) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf
    ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((X86WP.Heap.pointsToWords32 A vs ∗
        memRegion lo ((callEntry s 0).noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ F)
    rw [hsp, hsplit]
    xent
  · refine ⟨?_, ?_, hlen, ?_⟩
    · exact hrdi
    · exact hrsi
    · show lo.toNat + 16 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp, hsub]; lia
  · intro s' hres
    intro mm hmm
    refine hret s' hres mm (SepProp.Satisfies.mono ?_ hmm)
    show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((X86WP.Heap.pointsToWords32 A vs ∗
        memRegion lo ((callEntry s 0).noMem.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ F) ⊢ _
    rw [hsp, hsplit]
    xent
  · intro ra a' s' h _
    exact h.elim
  · refine ⟨hacc, ?_⟩
    show StackArea lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end Wp

/-! ## The name lists the text builds (model side) -/

/-- A constructor's name as the u32 the A array holds. -/
def cn32 (c : CValH × Nat) : BitVec 32 := BitVec.ofNat 32 c.1.name

/-- A member's constructors' names. -/
def mcs (m : MemberShape) : List (BitVec 32) := m.ctors.map cn32

/-- Member `i`'s constructor count. -/
def nct (p : BlockShape) (i : Nat) : Nat := (p.members.getD i default).ctors.length

/-- The constructors of the first `i` members. -/
def ncs (p : BlockShape) (i : Nat) : Nat := ((p.members.take i).map (fun m => m.ctors.length)).sum

/-- The A array after member `i`'s first `j` constructors. -/
def cpre (p : BlockShape) (i j : Nat) : List (BitVec 32) :=
  ((p.members.take i).map mcs).flatten ++ ((p.members.getD i default).ctors.take j).map cn32

/-- The M array after `i` members. -/
def mpre (p : BlockShape) (i : Nat) : List (BitVec 32) :=
  (p.members.take i).map (fun m => BitVec.ofNat 32 m.cvT.name)

theorem flat_mcs_length : ∀ l : List MemberShape, ((l.map mcs).flatten).length = (l.map (fun m => m.ctors.length)).sum
  | [] => rfl
  | m :: l => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, flat_mcs_length l, mcs,
      List.length_map]

theorem cpre_length (p : BlockShape) (i j : Nat) (hj : j ≤ nct p i) : (cpre p i j).length = ncs p i + j := by
  unfold cpre ncs
  rw [List.length_append, flat_mcs_length, List.length_map, List.length_take]
  unfold nct at hj
  lia

theorem take_succ_getD {α : Type} [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i default] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem ncs_succ (p : BlockShape) (i : Nat) (hi : i < p.k) : ncs p (i + 1) = ncs p i + nct p i := by
  unfold ncs nct
  rw [take_succ_getD _ _ hi, List.map_append, List.sum_append]
  simp

theorem cpre_step (p : BlockShape) (i j : Nat) (hj : j < nct p i) :
    cpre p i (j + 1) = cpre p i j ++ [cn32 ((p.members.getD i default).ctors.getD j default)] := by
  unfold cpre
  unfold nct at hj
  rw [take_succ_getD _ _ hj, List.map_append, List.append_assoc]
  rfl

theorem cpre_next (p : BlockShape) (i : Nat) (hi : i < p.k) : cpre p i (nct p i) = cpre p (i + 1) 0 := by
  unfold cpre nct
  rw [List.take_length, take_succ_getD _ _ hi, List.map_append, List.flatten_append, List.take_zero,
    List.map_nil, List.append_nil]
  simp [mcs]

theorem cpre_all (p : BlockShape) : cpre p p.k 0 = p.allCtors.map cn32 := by
  unfold cpre BlockShape.allCtors BlockShape.k
  rw [List.take_length, List.take_zero, List.map_nil, List.append_nil, List.map_flatten, List.map_map]
  rfl

theorem ncs_all (p : BlockShape) : ncs p p.k = p.allCtors.length := by
  have h := cpre_length p p.k 0 (Nat.zero_le _)
  rw [cpre_all, List.length_map, Nat.add_zero] at h
  exact h.symm

theorem ncs_zero (p : BlockShape) : ncs p 0 = 0 := by simp [ncs]

theorem cpre_zero (p : BlockShape) : cpre p 0 0 = [] := by simp [cpre]

theorem mpre_zero (p : BlockShape) : mpre p 0 = [] := by simp [mpre]

theorem ncs_le (p : BlockShape) (i : Nat) : ncs p i ≤ ncs p p.k := by
  unfold ncs BlockShape.k
  rw [List.take_length]
  conv => rhs; rw [← List.take_append_drop i p.members]
  rw [List.map_append, List.sum_append]
  lia

theorem cn32_toNat (l : List (CValH × Nat)) (h : ∀ c ∈ l, c.1.name < 2 ^ 32) :
    (l.map cn32).map BitVec.toNat = l.map (·.1.name) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp, cn32, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h c hc)

theorem mpre_length (p : BlockShape) (i : Nat) (hi : i ≤ p.k) : (mpre p i).length = i := by
  unfold mpre BlockShape.k at *
  rw [List.length_map, List.length_take]; lia

theorem mpre_succ (p : BlockShape) (i : Nat) (hi : i < p.k) :
    mpre p (i + 1) = mpre p i ++ [BitVec.ofNat 32 (p.members.getD i default).cvT.name] := by
  unfold mpre
  rw [take_succ_getD _ _ hi, List.map_append]
  rfl

theorem mpre_all (p : BlockShape) : mpre p p.k = p.members.map (fun m => BitVec.ofNat 32 m.cvT.name) := by
  unfold mpre BlockShape.k
  rw [List.take_length]

theorem mn32_toNat (p : BlockShape) (h : ∀ m ∈ p.members, m.cvT.name < 2 ^ 32) :
    (p.members.map (fun m => BitVec.ofNat 32 m.cvT.name)).map BitVec.toNat = p.memberNames := by
  unfold BlockShape.memberNames
  rw [List.map_map]
  apply List.map_congr_left
  intro m hm
  simp only [Function.comp, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h m hm)

/-! ## Records of the chunks the loops read -/

/-- Member `i`'s MS entry (5 words) is a record of the chunks. -/
theorem ms_entry_in {R : RO} {hdr mw : List (BitVec 64)} {k i : Nat} (hIm : InRO R (G2.shMembers hdr) mw)
    (hml : mw.length = 5 * k) (hi : i < k) :
    InRO R (G2.shMembers hdr + BitVec.ofNat 64 (40 * i)) ((mw.drop (5 * i)).take 5) := by
  have := InRO.sub hIm (5 * i) 5 (by lia)
  rwa [addr40] at this

/-- A copy of a record of the chunks, at the address `r` (a register's value). -/
theorem ro_copy {R : RO} {a r : BitVec 64} {rec : List (BitVec 64)} {F : SepProp} (hin : InRO R a rec)
    (har : a = r) : ROCells R ∗ F ⊢ (r ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ F) := by
  subst har
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hin)) ?_
  xent

/-! ## The knot cells with `S_OVL_N` and the two pins apart -/

section KC

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))

/-- `EnvCells` but the word `S_OVL_N` (S + 536). -/
def EnvRest (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

omit [XHost] in
theorem envCells_split (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    ConLecheX86.Prove.Env.EnvCells S e =
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ EnvRest S e := by
  unfold ConLecheX86.Prove.Env.EnvCells EnvRest
  ac_rfl

/-- The knot cells but `S_OVL_N`. -/
def KR536 (S B : BitVec 64) (x : KImg (tierE W K I hI hN).V) : SepProp :=
  ConLecheX86.Prove.Store.StoreCells2 B S x.img ∗ (tierE W K I hI hN).V.T.cells S x.tv ∗
    EnvRest S x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (tierE W K I hI hN).V.keptCells S B x.kept

theorem kc_536 (S B : BitVec 64) (x : KImg (tierE W K I hI hN).V) :
    ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V S B x =
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.Prove.Env.EnvImg.n x.env)) ∗ KR536 W K I hI hN S B x := by
  unfold ConLecheX86.F2.Prove.F7.KCells KR536
  have key : ∀ (A B' C D : SepProp) (e : ConLecheX86.Prove.Env.EnvImg),
      A ∗ B' ∗ ConLecheX86.Prove.Env.EnvCells S e ∗ C ∗ D =
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ A ∗ B' ∗ EnvRest S e ∗ C ∗ D := by
    intro A B' C D e
    rw [envCells_split]; ac_rfl
  exact key _ _ _ _ x.env

/-- The knot cells but the two pins (H slots 43, 44). -/
def KRH (S B : BitVec 64) (x : KImg (tierE W K I hI hN).V) : SepProp :=
  ConLecheX86.Prove.Store.StoreCells2 B S x.img ∗ (tierE W K I hI hN).V.T.cells S x.tv ∗
    (tierE W K I hI hN).V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) (x.hs.take 43) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8372#64) (x.hs.drop 45) ∗ (tierE W K I hI hN).V.keptCells S B x.kept

theorem kc_pins (S B : BitVec 64) (x : KImg (tierE W K I hI hN).V) (hl : 44 < x.hs.length) :
    ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V S B x =
      ((S + 8364#64) ↦₃₂ x.hs.getD 43 0#32) ∗ ((S + 8368#64) ↦₃₂ x.hs.getD 44 0#32) ∗ KRH W K I hI hN S B x := by
  unfold ConLecheX86.F2.Prove.F7.KCells KRH
  rw [ConLecheX86.Prove.Store.words32_cell _ x.hs 43 (by lia)]
  have hd : x.hs.drop (43 + 1) = x.hs[44] :: x.hs.drop 45 := List.drop_eq_getElem_cons (by lia)
  rw [hd, ConLecheX86.Prove.Store.pointsToWords32_cons]
  have g44 : x.hs.getD 44 0#32 = x.hs[44] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]; rfl
  rw [g44]
  have a1 : S + 8192#64 + BitVec.ofNat 64 (4 * 43) = S + 8364#64 := by
    rw [BitVec.add_assoc]; rfl
  have a2 : S + 8364#64 + 4#64 = S + 8368#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : S + 8368#64 + 4#64 = S + 8372#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2, a3]
  ac_rfl

end KC

/-! ## The cut table -/

/-- The ghost after the first `ib_alloc` (the A array at `a.rt`): the image, the fuel word, the room's top. -/
structure GA (T : TierI) where
  x : KImg T.V
  φ : Nat
  rt1 : BitVec 64

/-- The ghost after the second `ib_alloc` (the M array at `rt1`). -/
structure GM (T : TierI) where
  x : KImg T.V
  φ : Nat
  rt1 : BitVec 64
  rt2 : BitVec 64

inductive Cut (T : TierI)
  | entry
  | sum (i : Nat)
  | fill (i : Nat) (g : GA T)
  | fctor (i j : Nat) (g : GA T)
  | mfill (i : Nat) (g : GM T)
  | bool (i : Nat) (g : GM T)
  | done (g : GM T)

/-- The frame of seven words at the loops' `rsp` `r`: the return address, the four saved registers, the two
locals (PASS, TL) and the entry's overlay count. -/
def Frame (ra : Int64) (t : MachineData) (r n0 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 16#64) 8 ∗
    memRegion (r + 8#64) 8 ∗ (r ↦₆₄ n0)

/-- The frame at `r - 56` (`r` the entry's `rsp`). -/
theorem Frame_sub56 (ra : Int64) (t : MachineData) (r n0 : BitVec 64) :
    Frame ra t (r - 56#64) n0 = (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      ((r - 56#64) ↦₆₄ n0) := by
  unfold Frame
  rw [show r - 56#64 + 56#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 56#64 + 48#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 40#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 56#64 + 32#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 24#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 56#64 + 16#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

section Table

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- The overlay count of the entry (`S_OVL_N`, the view's overlay length). -/
abbrev n0 (a : IArgs (tierE W K I hI hN) CbA) : BitVec 64 := BitVec.ofNat 64 a.fe.ovl.length

/-- What holds at every loop head. -/
def Base (a : IArgs (tierE W K I hI hN) CbA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (cbIC W K I hI hN QV BK FA PS nd).args a s0 ∧
      (cbIC W K I hI hN QV BK FA PS nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ROCoh a.a.R

/-- The ghost after the first `ib_alloc`. -/
def GAok (a : IArgs (tierE W K I hI hN) CbA) (g : GA (tierE W K I hI hN)) : Prop :=
  KRep (tierE W K I hI hN).V a.fe g.x a.σ ∧ IGeom (tierE W K I hI hN) a.x g.x ∧ KAcc (tierE W K I hI hN).V a.S a.B g.x ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img g.x.img ∧
    g.rt1.toNat = a.rt.toNat + round8 (4 * a.a.p.allCtors.length) ∧ IbRoomOK a.rb g.rt1 a.rl

/-- The ghost after the second `ib_alloc`. -/
def GMok (a : IArgs (tierE W K I hI hN) CbA) (g : GM (tierE W K I hI hN)) : Prop :=
  KRep (tierE W K I hI hN).V a.fe g.x a.σ ∧ IGeom (tierE W K I hI hN) a.x g.x ∧ KAcc (tierE W K I hI hN).V a.S a.B g.x ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img g.x.img ∧
    g.rt1.toNat = a.rt.toNat + round8 (4 * a.a.p.allCtors.length) ∧
    g.rt2.toNat = g.rt1.toNat + round8 (4 * a.a.p.k) ∧ IbRoomOK a.rb g.rt2 a.rl

def NoPin (a : IArgs (tierE W K I hI hN) CbA) (i : Nat) : Prop :=
  ∀ m, m < i → (a.a.p.members.getD m default).cvT.name ≠ (a.x.hs.getD 43 0#32).toNat ∧
    (a.a.p.members.getD m default).cvT.name ≠ (a.x.hs.getD 44 0#32).toNat

/-- The two lists are without duplicates. -/
def Nodups (p : BlockShape) : Prop :=
  nameNodup (p.allCtors.map (·.1.name)) = true ∧ nameNodup p.memberNames = true

def cuts (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (tierE W K I hI hN)) where
  lab
    | .entry => "ib_check_block"
    | .sum _ => "ib_check_block__sum"
    | .fill _ _ => "ib_check_block__fill"
    | .fctor _ _ _ => "ib_check_block__fctor"
    | .mfill _ _ => "ib_check_block__mfill"
    | .bool _ _ => "ib_check_block__bool"
    | .done _ => "ib_check_block__booldone"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (cbIC W K I hI hN QV BK FA PS nd).args a s ∧
        (cbIC W K I hI hN QV BK FA PS nd).acc a s
    | .sum i => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧
        s.regs.rdx.toBitVec = G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧
        s.regs.rcx.toBitVec.toNat = a.a.p.k - i ∧ s.regs.rax.toBitVec.toNat = ncs a.a.p i ∧ i ≤ a.a.p.k
    | .fill i g => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧
        s.regs.rdx.toBitVec = G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧
        s.regs.rcx.toBitVec.toNat = a.a.p.k - i ∧ s.regs.r10.toBitVec = a.rt + BitVec.ofNat 64 (4 * ncs a.a.p i) ∧
        s.regs.r12.toBitVec = a.rt ∧ s.regs.r13.toBitVec.toNat = a.a.p.allCtors.length ∧ i ≤ a.a.p.k ∧
        GAok W K I hI hN a g
    | .fctor i j g => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧
        s.regs.rdx.toBitVec = G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧
        s.regs.rcx.toBitVec.toNat = a.a.p.k - i ∧
        s.regs.r10.toBitVec = a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + j)) ∧
        s.regs.r12.toBitVec = a.rt ∧ s.regs.r13.toBitVec.toNat = a.a.p.allCtors.length ∧
        s.regs.r8.toBitVec = G2.shCtors a.a.hdr + BitVec.ofNat 64 (24 * (lo32 a.a.mw (5 * i + 2)).toNat) +
          BitVec.ofNat 64 (24 * j) ∧
        s.regs.r9.toBitVec.toNat = nct a.a.p i - j ∧ i < a.a.p.k ∧ j ≤ nct a.a.p i ∧ GAok W K I hI hN a g
    | .mfill i g => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧
        s.regs.rdx.toBitVec = G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧
        s.regs.rcx.toBitVec.toNat = a.a.p.k - i ∧ s.regs.r10.toBitVec = g.rt1 + BitVec.ofNat 64 (4 * i) ∧
        s.regs.r12.toBitVec = g.rt1 ∧ i ≤ a.a.p.k ∧ GMok W K I hI hN a g ∧
        nameNodup (a.a.p.allCtors.map (·.1.name)) = true
    | .bool i g => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧
        s.regs.rdx.toBitVec = G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧
        s.regs.rcx.toBitVec.toNat = a.a.p.k - i ∧ i ≤ a.a.p.k ∧ GMok W K I hI hN a g ∧ Nodups a.a.p ∧
        NoPin W K I hI hN a i
    | .done g => fun s => Base W K I hI hN QV BK FA PS nd a t s ∧ GMok W K I hI hN a g ∧ Nodups a.a.p ∧
        NoPin W K I hI hN a a.a.p.k
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((cbIC W K I hI hN QV BK FA PS nd).pre a t.noMem ∗ R))
    | .sum _ => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .fill i g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ X86WP.Heap.pointsToWords32 a.rt (cpre a.a.p i 0) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * ncs a.a.p i))
          (round8 (4 * a.a.p.allCtors.length) - 4 * ncs a.a.p i) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .fctor i j g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ X86WP.Heap.pointsToWords32 a.rt (cpre a.a.p i j) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + j)))
          (round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j)) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .mfill i g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt1.toNat - a.rt.toNat) ∗
        X86WP.Heap.pointsToWords32 g.rt1 (mpre a.a.p i) ∗
        memRegion (g.rt1 + BitVec.ofNat 64 (4 * i)) (round8 (4 * a.a.p.k) - 4 * i) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .bool _ g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .done g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 67
    | .sum i => fun _ => 2 ^ 66 + (a.a.p.k - i)
    | .fill i _ => fun _ => 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i)
    | .fctor i j _ => fun _ => 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i - 1) + 1 + (nct a.a.p i - j)
    | .mfill i _ => fun _ => 2 ^ 34 + (a.a.p.k - i)
    | .bool i _ => fun _ => 1 + (a.a.p.k - i)
    | .done _ => fun _ => 0

end Table

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
