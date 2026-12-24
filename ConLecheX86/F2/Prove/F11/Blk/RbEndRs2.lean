-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Prove.F11.Blk.RbHeap2
import ConLecheX86.F2.Prove.F11.Blk.RbRO2
import ConLecheX86.F2.Prove.F11.Blk.RbEndMs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLoops2
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Mech.CallRoom
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE any_frame)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The model's counts are below `2^32` -/

section Bound
variable {σ : Type} [IndCtx σ]

set_option linter.unusedSectionVars false

/-- Every answer of a run of `x` that succeeds satisfies `P`. -/
def InePost {α : Type} (x : AM σ α) (P : α → Prop) : Prop :=
  ∀ s a s', x s = .ok (a, s') → P a

theorem ine_post_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : InePost (pure a : AM σ α) P := by
  intro s b s' hr
  have e : (pure a : AM σ α) s = .ok (a, s) := rfl
  rw [e] at hr
  cases hr
  exact h

theorem ine_post_fail {α : Type} {e : CheckError} {P : α → Prop} : InePost (fail e : AM σ α) P := by
  intro s b s' hr
  have e' : (fail e : AM σ α) s = .error e.exit := rfl
  rw [e'] at hr
  cases hr

theorem ine_post_bind {α β : Type} {x : AM σ α} {f : α → AM σ β} {Q : α → Prop} {P : β → Prop}
    (hx : InePost x Q) (hf : ∀ a, Q a → InePost (f a) P) : InePost (x >>= f) P := by
  intro s b s' hr
  have e : (x >>= f) s = (x s >>= fun p => f p.1 p.2) := StateT.run_bind x f s
  rw [e] at hr
  cases hx' : x s with
  | error e => rw [hx'] at hr; cases hr
  | ok p =>
    rw [hx'] at hr
    exact hf p.1 (hx s p.1 p.2 hx') p.2 b s' hr

theorem ine_post_true {α : Type} (x : AM σ α) : InePost x (fun _ => True) := fun _ _ _ _ => trivial

theorem ine_post_mono {α : Type} {x : AM σ α} {P Q : α → Prop} (h : InePost x P) (hpq : ∀ a, P a → Q a) :
    InePost x Q :=
  fun s a s' hr => hpq a (h s a s' hr)

/-- `piBinders fuel` answers at most `fuel` binders. -/
theorem ine_piBinders_len : ∀ (fuel : Nat) (h : Handle),
    InePost (piBinders (σ := σ) fuel h) (fun r => r.1.length ≤ fuel)
  | 0, _ => by
    simp only [piBinders]
    exact ine_post_fail
  | fuel + 1, h => by
    simp only [piBinders]
    refine ine_post_bind (ine_post_true _) (fun tg _ => ?_)
    split
    · refine ine_post_bind (ine_post_true _) (fun v _ => ?_)
      split
      · exact ine_post_fail
      · refine ine_post_bind (ine_piBinders_len fuel _) (fun r hr => ?_)
        obtain ⟨bs, e⟩ := r
        exact ine_post_pure (by simp only [List.length_cons] at hr ⊢; omega)
    · exact ine_post_pure (by simp)

/-- `findM?` answers an element of the list. -/
theorem ine_findM_mem {α : Type} (p : α → AM σ Bool) : ∀ (l : List α),
    InePost (l.findM? p) (fun q => ∀ x, q = some x → x ∈ l)
  | [] => ine_post_pure (by intro x hx; cases hx)
  | a :: as => by
    simp only [List.findM?]
    refine ine_post_bind (ine_post_true _) (fun b _ => ?_)
    cases b
    · exact ine_post_mono (ine_findM_mem p as) (fun q hq x hx => List.mem_cons_of_mem _ (hq x hx))
    · exact ine_post_pure (by intro x hx; cases hx; exact List.mem_cons_self)

/-- `blockCounts`' second count is below `2^32` when the recursor's `mI` is. -/
theorem ine_blockCounts_lt (nPd k nC nR : Nat) (cvT : CValH) (r : Option (Nat × Nat))
    (hr : ∀ mI rP, r = some (mI, rP) → mI < 2 ^ 32) :
    InePost (blockCounts (σ := σ) nPd k nC nR cvT r) (fun e => ∀ c, e = .ok c → c.2 < 2 ^ 32) := by
  unfold blockCounts
  refine ine_post_bind (ine_piBinders_len _ _) (fun bsr hbs => ?_)
  obtain ⟨bs, res⟩ := bsr
  refine ine_post_bind (ine_post_true _) (fun v _ => ?_)
  split
  · dsimp only
    split
    · refine ine_post_pure ?_
      intro c hc
      cases hc
      simp only [coreWalkFuel] at hbs
      simp only
      omega
    · exact ine_post_pure (by intro c hc; cases hc)
  · split
    · exact ine_post_pure (by intro c hc; cases hc)
    · rename_i mI rP
      have hmI := hr mI rP rfl
      refine ine_post_bind (ine_post_true _) (fun ck _ => ?_)
      split
      · exact ine_post_pure (by intro c hc; cases hc)
      · split
        · exact ine_post_pure (by intro c hc; cases hc; simp only; omega)
        · split
          · refine ine_post_bind (ine_post_true _) (fun _ _ => ine_post_bind (ine_post_true _) (fun _ _ => ?_))
            split
            · exact ine_post_pure (by intro c hc; cases hc; simp only; omega)
            · exact ine_post_pure (by intro c hc; cases hc)
          · exact ine_post_pure (by intro c hc; cases hc)

/-- **Every count `blockMemberCounts` answers is below `2^32`** when every recursor's `mI` is. -/
theorem ine_bmc_lt (nPd k nC : Nat) (names : List Handle) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (hrs : ∀ q ∈ rs, q.2.1 < 2 ^ 32) : ∀ (m : Nat) (ts : List CValH),
    InePost (blockMemberCounts (σ := σ) nPd k nC names rs m ts)
      (fun e => ∀ ns, e = .ok ns → ∀ x ∈ ns, x < 2 ^ 32)
  | _, [] => by
    simp only [blockMemberCounts]
    exact ine_post_pure (by intro ns h; cases h; simp)
  | m, cvT :: ts => by
    simp only [blockMemberCounts]
    refine ine_post_bind (ine_findM_mem _ rs) (fun q hq => ?_)
    refine ine_post_bind (ine_blockCounts_lt nPd k nC rs.length cvT _ ?_) (fun e he => ?_)
    · intro mI rP h
      cases q with
      | none => cases h
      | some q =>
        cases h
        exact hrs q (hq q rfl)
    · cases e with
      | error _ => exact ine_post_pure (by intro ns h; cases h)
      | ok c =>
        refine ine_post_bind (ine_bmc_lt nPd k nC names rs hrs (m + 1) ts) (fun e2 he2 => ?_)
        cases e2 with
        | error _ => exact ine_post_pure (by intro ns h; cases h)
        | ok ns' =>
          refine ine_post_pure ?_
          intro ns h x hx
          cases h
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact he c rfl
          · exact he2 ns' rfl x hx'

end Bound

/-! ## `MS_NIDX` written -/

/-- MC's `hi_store_eq`: `setHi32` as the concatenation of the halves. -/
theorem ine_hi_store (w r : BitVec 64) (n : Nat) (h : r.toNat % 2 ^ 32 = n % 2 ^ 32) :
    BitVec.setWidth 32 r ++ w.extractLsb' 0 32 = setHi32 w n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [setHi32, hm]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [h32]; omega
  · simp [h32]
    have e1 : r.toNat.testBit (i - 32) = (r.toNat % 2 ^ 32).testBit (i - 32) := by
      rw [Nat.testBit_mod_two_pow]; simp; omega
    have e2 : n.testBit (i - 32) = (n % 2 ^ 32).testBit (i - 32) := by
      rw [Nat.testBit_mod_two_pow]; simp; omega
    have h1 : i - 32 < 32 := by omega
    have h2 : i < 64 := by omega
    have h3 : i - 32 < 64 := by omega
    simp only [h1, h2, h3, decide_true, Bool.true_and, BitVec.getLsbD, e1, e2, h]

theorem ine_setHi_toNat (w : BitVec 64) (v : Nat) :
    (setHi32 w v).toNat = v % 2 ^ 32 * 2 ^ 32 + w.toNat % 2 ^ 32 := by
  rw [← ine_hi_store w (BitVec.ofNat 64 v) v (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.toNat_append_eq_mul_add]
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem ine_lo_setHi (w : BitVec 64) (v : Nat) : BitVec.setWidth 32 (setHi32 w v) = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ine_setHi_toNat]
  omega

theorem ine_hi_setHi (w : BitVec 64) (v : Nat) :
    (BitVec.setWidth 32 (setHi32 w v >>> 32)).toNat = v % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ine_setHi_toNat]
  omega

theorem ine_msSet_ne (mw : List (BitVec 64)) (ns : List Nat) (i : Nat) (h : i % 5 ≠ 1) :
    (msSetNIdx mw ns).getD i 0#64 = mw.getD i 0#64 := by
  simp only [msSetNIdx, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases mw[i]? <;> simp [h]

theorem ine_msSet_eq (mw : List (BitVec 64)) (ns : List Nat) (i : Nat) (h : i % 5 = 1) (hi : i < mw.length) :
    (msSetNIdx mw ns).getD i 0#64 = setHi32 (mw.getD i 0#64) (ns.getD (i / 5) 0) := by
  simp only [msSetNIdx, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  simp [h]

variable {T : TierI}

theorem ine_msUpTo {a : IArgs T RbA} {mw : List (BitVec 64)} {ns : List Nat} (h : MsUpTo a mw a.a.nT) :
    MsUpTo a (msSetNIdx mw ns) a.a.nT := by
  refine ⟨by rw [msSetNIdx, List.length_mapIdx]; exact h.1, fun m cv hm hcv => ?_⟩
  have hw := h.2 m cv hm hcv
  have hl := h.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32]; rw [ine_msSet_ne _ _ _ (by omega)]; exact hw.name
  · simp only [hi32]; rw [ine_msSet_ne _ _ _ (by omega)]; exact hw.type
  · simp only [lo32]; rw [ine_msSet_eq _ _ _ (by omega) (by omega), ine_lo_setHi]; exact hw.dtype
  · rw [ine_msSet_ne _ _ _ (by omega)]; exact hw.lps
  · rw [ine_msSet_ne _ _ _ (by omega)]; exact hw.flags

/-- `MS_NIDX` of every member is its count, the counts below `2^32`. -/
theorem ine_msNIdx {a : IArgs T RbA} {mw : List (BitVec 64)} {ns : List Nat} (hl : mw.length = 5 * a.a.nT)
    (hb : ∀ x ∈ ns, x < 2 ^ 32) : MsNIdx a (msSetNIdx mw ns) ns := by
  intro m hm
  have hg : ns.getD m 0 < 2 ^ 32 := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : ns[m]? with
    | none => simp
    | some x => simp only [Option.getD_some]; exact hb x (List.mem_of_getElem? hx)
  simp only [hi32]
  rw [ine_msSet_eq _ _ _ (by omega) (by omega), ine_hi_setHi, show (5 * m + 1) / 5 = m by omega]
  exact Nat.mod_eq_of_lt hg

/-- The BLOCK entry's header word is below `top`. -/
theorem ine_hdr_lt {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : F1.Decl.BlockAt bw top o block) :
    o < top := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hmem⟩ := h
  omega

/-- A callee's post `∃ v, ⌜φ v⌝ ∗ C v` beside the room, opened. -/
theorem ine_wpS_post [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ v, φ v → wpS p Q E s (Satisfies (A ∗ (C v ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ v, ⌜φ v⌝ ∗ C v) ∗ F))) := by
  rw [sepExists_sepConj, sepConj_sepExists]
  intro m ⟨hh, ⟨v, hv⟩, hk⟩
  dsimp only at hv
  rw [sepConj_assoc, sepConj_pure_left_comm, pure_sepConj] at hv
  exact h v hv.1 m ⟨hh, hv.2, hk⟩

theorem ine_ce_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

section Region
variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_rsEnd {k : Nat} (hk : XInfixAt RbCode.code k)
    (hmc : (@memberCountsC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_member_counts"))
    (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.rsEnd w) := by
  xenter hk
  have hfx := hpre.toFx
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨-, h15, ⟨⟨-, -, -, hnPd, hblk, htop, hbbw, hlive⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, hroomacc, ⟨hbacc, -⟩, harea⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hnT16 : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnC16 : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnR16 : a.a.nR < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnT0 := hfx.nT0
  have hfit := hfx.fit
  have hroom := hfx.room.le2
  have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
  have hWr := hroomacc.2.2.2
  have hrbx := hpre.rbx
  have hhdr := hpre.hdr
  have hhdl : w.hdr.length = 9 := hhdr.len
  have hmwl : w.mw.length = 5 * a.a.nT := hpre.ms.1
  have hrwl : w.rw.length = 6 * a.a.nR := hpre.rs.1
  have hcvl : (cvTs a).length = a.a.nT := (parts_len hblk).1
  have hrcl : (recs a).length = a.a.nR := (parts_len hblk).2.2
  have ho := ine_hdr_lt hblk
  have hB : s.regs.r15.toBitVec = a.B := by rw [hfx.r15]; exact h15
  have hms6 : w.hdr.getD 6 (0 : BitVec 64) = msA a := hhdr.ms
  have hrs8 : w.hdr.getD 8 (0 : BitVec 64) = rsA a := hhdr.rs
  have hbk5 : w.hdr.getD 5 (0 : BitVec 64) = a.a.a := hhdr.blk
  have hRh : RdOK s.regs.rbx.toBitVec 72 := by
    rw [hrbx]; have := (RdOK.of_wr hWr).sub 0 72 (by omega); simpa using this
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 := congrArg BitVec.toNat hfx.sp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hal := hfx.al
  have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := a.lo.isLt; omega
  have hstk0 : StackAt 0 (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
    (harea.below (n := 80) (by omega)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8 := by
    rw [hfx.sp]; bv_omega
  have hmI : ∀ q ∈ recs a, q.2.1 < 2 ^ 32 := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hW := hpre.rs.2 j (recs a)[j] (by omega) (List.getElem?_eq_getElem hj)
    rw [← hW.mI]; exact BitVec.isLt _
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList, KCells, StoreCells2] at hmem ⊢
  rw [RbRO.wordsRO_cell a.a.b.bb a.a.b.bw a.a.o (by omega),
    show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl, ← hrbx] at hmem ⊢
  xrun hk
  xcallRe hmc with (⟨a.σ, w.x.img, s.regs.rbx.toBitVec, w.hdr, w.mw, w.rw, a.a.b.bw.getD a.a.o 0#64, names a,
    cvTs a, recs a⟩ : MCArgs RState)
  case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [Reg64s.get64, memberCountsC, MCCells, MCArgs.msA, MCArgs.rsA, MCArgs.blkA, ine_ce_r15]
    rw [hlo', hms6, hrs8, hbk5, hB]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hfx.df
  case hargs =>
    refine ⟨rfl, ?_⟩
    refine @MCOK.mk RState T.I _ ?_ ?_ hhdl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [T.store_eq]; exact hfx.rep.1.wf2
    · rw [T.store_eq]; exact hfx.rep.1.arena
    · show w.mw.length = 5 * (lo32 w.hdr 0).toNat
      rw [hhdr.k]; exact hmwl
    · show w.rw.length = 6 * (lo32 w.hdr 1).toNat
      rw [hhdr.nr]; exact hrwl
    · show (cvTs a).length = (lo32 w.hdr 0).toNat
      rw [hhdr.k]; exact hcvl
    · show (recs a).length = (lo32 w.hdr 1).toNat
      rw [hhdr.nr]; exact hrcl
    · show (lo32 w.hdr 0).toNat < 2 ^ 16
      rw [hhdr.k]; exact hnT16
    · show (lo32 w.hdr 1).toNat < 2 ^ 16
      rw [hhdr.nr]; exact hnR16
    · intro m hm
      have hm' : m < a.a.nT := by have : m < (cvTs a).length := hm; omega
      refine ⟨(hpre.ms.2 m _ hm' (List.getElem?_eq_getElem hm)).type, ?_⟩
      obtain ⟨caps, hget⟩ := RbLoops.cvTs_get a.a.block m _ (List.getElem?_eq_getElem hm)
      have hl := (hlive.cv _ (List.mem_of_getElem? hget)).1.2
      rw [T.store_eq]; exact hl
    · intro j hj
      have hj' : j < a.a.nR := by have : j < (recs a).length := hj; omega
      have hW := hpre.rs.2 j _ hj' (List.getElem?_eq_getElem hj)
      exact ⟨hW.mI, hW.rP, hW.tgt⟩
  case hacc =>
    refine ⟨?_, hRh, ?_, ?_, ?_, ?_⟩
    · show RdOK s.regs.r15.toBitVec (4 * w.x.img.us.length)
      rw [hB]; exact hfx.kacc.1.2.1
    · show RdOK (w.hdr.getD 6 0#64) (8 * w.mw.length)
      rw [hhdr.ms, hmwl]; exact RdOK.of_wr (hWr.sub 72 _ (by omega))
    · show WrOK (w.hdr.getD 6 0#64) (8 * w.mw.length)
      rw [hhdr.ms, hmwl]; exact hWr.sub 72 _ (by omega)
    · show RdOK (w.hdr.getD 8 0#64) (8 * w.rw.length)
      rw [hhdr.rs, hrwl]; exact RdOK.of_wr (hWr.sub (72 + 40 * a.a.nT + 24 * a.a.nC) _ (by omega))
    · show RdOK (w.hdr.getD 5 0#64) 8
      rw [hhdr.blk]; exact hbacc.sub (8 * a.a.o) 8 (by omega)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [← e80]; exact hstk0
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ibC.out_end_of T hg ?_ ?_ hfx.kept ?_))
    · rw [F7.callEntry_r14]; exact hfx.r14
    · rw [F7.callEntry_r15]; exact hfx.r15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s' hres
    simp only [Reg64s.get64]
    rw [hlo']
    refine ine_wpS_post (fun ns hns => ?_)
    have hcnt : CountsOK T a ns := by
      simp only [CountsOK]
      rw [← hhdr.np, ← hhdr.k]
      exact hns
    have hns32 : ∀ x ∈ ns, x < 2 ^ 32 :=
      @ine_bmc_lt RState T.I _ _ _ _ _ hmI 0 (cvTs a) a.σ (.ok ns) a.σ hcnt ns rfl
    simp only [MCCells, MCArgs.msA, MCArgs.rsA, MCArgs.blkA, ine_ce_r15]
    rw [hms6, hrs8, hbk5, hB]
    xrun hk
    xcut (.tl 0 ns { w with mw := msSetNIdx w.mw ns })
    · refine
        { toCntPre :=
            { toFx := { hfx with df := rfl }, rbx := hpre.rbx, hdr := hpre.hdr, ms := ine_msUpTo hpre.ms,
              nidx := ine_msNIdx hmwl hns32, nm := hpre.nm, rs := hpre.rs, cnt := hcnt },
          le := Nat.zero_le _, rbp := ?_, r12 := ?_, tl := ?_ }
      · exact ine_rbp _ _ hhdr.k
      · show w.hdr.getD 6 0#64 = msA a + BitVec.ofNat 64 (40 * 0)
        rw [hhdr.ms]; simp
      · unfold TlUpTo; simp
    · rw [hrbx] at hm
      simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList, KCells, StoreCells2]
      rw [RbRO.wordsRO_cell a.a.b.bb a.a.b.bw a.a.o (by omega),
        show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl]
      xsep hm
    · show 10 * ph + (a.a.nT - 0) < 11 * ph
      simp only [ph]; omega

end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
