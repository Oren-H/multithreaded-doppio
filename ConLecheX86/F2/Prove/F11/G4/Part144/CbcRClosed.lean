import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcClosedPure
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.F2.Prove.F11.StreamClosed (bvP bvAns bvP_eq bvP_of_dec dec_of_view live_ent hdrD_of_ent)

namespace ClosedAux

theorem holds_left {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h1, P.holds h1 := by
  obtain ⟨h1, h2, -, -, hp, -⟩ := hh
  exact ⟨h1, hp⟩

theorem holds_right {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h2, Q.holds h2 := by
  obtain ⟨h1, h2, -, -, -, hq⟩ := hh
  exact ⟨h2, hq⟩

theorem pure_of_holds {φ : Prop} {P : SepProp} {h : Heap} (hh : (⌜φ⌝ ∗ P).holds h) : φ := by
  obtain ⟨h1, h2, -, -, ⟨-, hp⟩, -⟩ := hh
  exact hp

theorem holds_of_sat {P : SepProp} {m : Mem 64} (h : m ⊨ P) : ∃ hp : Heap, P.holds hp := by
  obtain ⟨hp, hh, -⟩ := h
  exact ⟨hp, hh⟩

/-- `round8` only grows. -/
theorem round8_ge (n : Nat) : n ≤ round8 n := by
  unfold round8
  lia

/-- Every slot whose payload chunk is in the heap fits its u32 cells. -/
theorem chunks_fits : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) (h : Heap),
    Ps.length = sls.length → (Dread.chunks sls Ps u w).holds h →
      ∀ sl ∈ sls, G4T.MinorSlot.SlotFits sl := by
  intro sls
  induction sls with
  | nil => intro _ _ _ _ _ _ sl hsl; exact absurd hsl (List.not_mem_nil)
  | cons sl sls ih =>
    intro Ps u w h hP hh sl' hsl'
    match Ps, hP with
    | P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP
      obtain ⟨mm, hh⟩ : ∃ mm : BitVec 64,
        (Dread.chunk sl u mm P ∗ Dread.chunks sls Ps mm w).holds h := hh
      rcases List.mem_cons.mp hsl' with rfl | hmem
      · obtain ⟨h1, h1h⟩ := holds_left hh
        exact (pure_of_holds h1h).2.2
      · obtain ⟨h2, h2h⟩ := holds_right hh
        exact ih Ps mm w h2 hP h2h sl' hmem

/-- Every slot of a SLOT region fits its u32 cells. -/
theorem slotsReg_fits {sls : List ClassSlot} {A M w : BitVec 64} {h : Heap}
    (hh : (Dread.SlotsReg sls A M w).holds h) : ∀ sl ∈ sls, G4T.MinorSlot.SlotFits sl := by
  unfold Dread.SlotsReg at hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh
  have hlen := (pure_of_holds hh).1
  rw [pure_sepConj] at hh
  obtain ⟨hc, hs⟩ := holds_right hh.2
  obtain ⟨hc2, hs2⟩ := holds_right hs
  obtain ⟨hc3, hs3⟩ := holds_right hs2
  exact chunks_fits sls Ps _ w hc3 hlen hs3

end ClosedAux

/-- **The SLOT region's own address order**: the motive positions follow the array, the payloads follow
them (`Dread.SlotsReg`'s pure part: `M = A + 24 n` and `M + round8 (4 n) ≤ w`). It is the link the cut's
chain has nowhere else: `ReadMadeAt` gives `RD + 32 ≤ SA` and `RC + 4 |recCls| ≤ q1`, and this gives
`SA ≤ RC`. -/
theorem slotsReg_order {sls : List ClassSlot} {A M w : BitVec 64} {h : Heap}
    (hh : (Dread.SlotsReg sls A M w).holds h) : A.toNat ≤ M.toNat ∧ M.toNat ≤ w.toNat := by
  unfold Dread.SlotsReg at hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh
  obtain ⟨-, hM, hw, -⟩ := ClosedAux.pure_of_holds hh
  lia

/-- The low half of the KEY word is `KEY_CNAME`. -/
theorem key_lo (ind lvls : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 ind ||| BitVec.ofNat 64 lvls <<< 32) = BitVec.ofNat 32 ind := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : i < 64 := by lia
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.zero_add,
    show (decide (i < 32)) = true from decide_eq_true hi,
    show (decide (i < 64)) = true from decide_eq_true h2,
    Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]

/-- The high half of the KEY word is `KEY_LVLS`. -/
theorem key_hi (ind lvls : Nat) (h : ind < 2 ^ 32) :
    BitVec.setWidth 32 ((BitVec.ofNat 64 ind ||| BitVec.ofNat 64 lvls <<< 32) >>> 32)
      = BitVec.ofNat 32 lvls := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : ind < 2 ^ (32 + i) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by lia) (by lia))
  have hlo : ind.testBit (32 + i) = false := by
    first
      | exact Nat.testBit_lt_two_pow h2
      | simp [Nat.testBit_to_div_mod, Nat.div_eq_of_lt h2]
      | simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]
  have h4 : 32 + i < 64 := by lia
  have h5 : i < 64 := by lia
  have h6 : ¬ (32 + i < 32) := by lia
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hlo,
    show (decide (i < 32)) = true from decide_eq_true hi,
    show (decide (i < 64)) = true from decide_eq_true h5,
    show (decide (32 + i < 64)) = true from decide_eq_true h4,
    show (decide (32 + i < 32)) = false from decide_eq_false h6,
    show 32 + i - 32 = i from by lia,
    Bool.true_and, Bool.and_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.or_false]

/-- A word of the earlier part of an appended list. -/
theorem getD_app_left (l1 l2 : List (BitVec 64)) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2).getD i 0#64 = l1.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- A word of the appended part. -/
theorem getD_app_right (l1 l2 : List (BitVec 64)) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i 0#64 = l2.getD (i - l1.length) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- **One more key's KEY record** at the end of the array: its three words stand for the key
(`KEY_CNAME | KEY_LVLS`, `KEY_DS`, `KEY_NDS`). -/
theorem keysOK_snoc {keys : List ClassKey} {kw : List (BitVec 64)} (h : KeysOK keys kw)
    (k : ClassKey) (A : BitVec 64) (n : Nat) (hn : n = k.ds.length)
    (hind : k.ind < 2 ^ 32) (hlvls : k.lvls < 2 ^ 32) (hnds : k.ds.length < 2 ^ 32) :
    KeysOK (keys ++ [k]) (kw ++ [BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32, A,
      BitVec.ofNat 64 n]) := by
  obtain ⟨hlen, hk⟩ := h
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; lia, ?_⟩
  intro i hi
  have hi' : i < keys.length + 1 := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using hi
  by_cases hlt : i < keys.length
  · obtain ⟨e1, e2, e3⟩ := hk i hlt
    have g1 : (kw ++ [BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32, A,
        BitVec.ofNat 64 n]).getD (3 * i) 0#64 = kw.getD (3 * i) 0#64 :=
      getD_app_left _ _ _ (by lia)
    have g3 : (kw ++ [BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32, A,
        BitVec.ofNat 64 n]).getD (3 * i + 2) 0#64 = kw.getD (3 * i + 2) 0#64 :=
      getD_app_left _ _ _ (by lia)
    have hkk : (keys ++ [k])[i]'hi = keys[i]'hlt := List.getElem_append_left hlt
    rw [hkk]
    unfold lo32 hi32
    rw [g1, g3]
    exact ⟨e1, e2, e3⟩
  · have hieq : i = keys.length := by lia
    have gl : (kw ++ [BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32, A,
        BitVec.ofNat 64 n]).getD (3 * i) 0#64
        = BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32 := by
      rw [getD_app_right _ _ _ (by lia), show 3 * i - kw.length = 0 from by lia]
      rfl
    have g3 : (kw ++ [BitVec.ofNat 64 k.ind ||| BitVec.ofNat 64 k.lvls <<< 32, A,
        BitVec.ofNat 64 n]).getD (3 * i + 2) 0#64 = BitVec.ofNat 64 n := by
      rw [getD_app_right _ _ _ (by lia), show 3 * i + 2 - kw.length = 2 from by lia]
      rfl
    have hkk : (keys ++ [k])[i]'hi = k := by
      first
        | simp [hieq]
        | (rw [List.getElem_append_right (show keys.length ≤ i from by lia)]; simp [hieq])
        | (subst hieq; simp)
    rw [hkk]
    unfold lo32 hi32
    rw [gl, g3, key_lo, key_hi _ _ hind]
    have h64 : k.ds.length < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hnds (Nat.pow_le_pow_right (by lia) (by lia))
    refine ⟨?_, ?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hind]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlvls]
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt h64,
        Nat.mod_eq_of_lt hnds]

/-- The classes of two slot lists, in order. -/
theorem classes_append (l1 l2 : List ClassSlot) :
    ClassRead.classes (l1 ++ l2) = ClassRead.classes l1 ++ ClassRead.classes l2 := by
  unfold ClassRead.classes
  rw [List.filterMap_append]

/-- The three words of one KEY record as three cells. -/
theorem words3 (a w0 w1 w2 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2]) = (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
    sepConj_emp, show a + 8#64 + 8#64 = a + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem hlbRun {σ : RState} {d w e : Nat} {b : Bool} (hw : ¬ (w = 0))
    (h : looseBVarInS σ.store w e d = some b) :
    (hasLooseBVarInH d w e).run σ = .ok (b, σ) := by
  simp only [hasLooseBVarInH, hw, ite_false, Red.readS, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind]
  rw [h]
  rfl

/-- Two free regions that meet join into one. -/
theorem regionJoin [XHost] {u m P : BitVec 64} (h1 : u.toNat ≤ m.toNat) (h2 : m.toNat ≤ P.toNat) :
    memRegion u (m.toNat - u.toNat) ∗ memRegion m (P.toNat - m.toNat) = memRegion u (P.toNat - u.toNat) := by
  have hm := m.isLt
  have hP := P.isLt
  have he : u + BitVec.ofNat 64 (m.toNat - u.toNat) = m := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hs := memRegion_split u (m.toNat - u.toNat) (P.toNat - m.toNat) (by lia)
  rw [he, show m.toNat - u.toNat + (P.toNat - m.toNat) = P.toNat - u.toNat by lia] at hs
  exact hs.symm

/-- **A key's handles stay live when the store only grows** (`Store.Ext`; a copy). -/
theorem keyLiveExt {k : ClassKey} {σ σ' : RState} (hx : σ.store.Ext σ'.store) (h : KeyLive k σ) :
    KeyLive k σ' := by
  refine ⟨?_, ?_, fun d hd => (h.2.2 d hd).ext hx⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h.1
    rw [ConLecheX86.Link.decodeN_ext hx hy]; rfl
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h.2.1
    rw [ConLecheX86.Link.decodeLs_ext hx hy]; rfl

/-- **A give-up's memory**: whatever the assertion holds, the exit asks only for `anyHeap ∗ R`. -/
theorem endAny [XHost] {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) :
    m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The region -/

set_option maxHeartbeats 1000000 in
theorem r_closed_gen (T : TierI) [XHost] {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (nd : Nat)
    (hlb : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : KGh T)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P (.closed g) s → (cuts T L nd a R ra t).pre (.closed g) s)
    (hup_closed : ∀ g' s, (cuts T L nd a R ra t).pre (.closed g') s → P (.closed g') s)
    (hup_slot : ∀ g' s, (cuts T L nd a R ra t).pre (.slot g') s → P (.slot g') s)
    (post : MachineState → Prop)
    (hend : ∀ {st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUp pc →
      st.regs.r14 = t.regs.r14 → st.regs.r15 = t.regs.r15 → st.df = false → Kept t st →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩)
    (hend_of : ∀ {t' st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUpAt t' pc st →
      t'.regs.r14 = t.regs.r14 → t'.regs.r15 = t.regs.r15 → Kept t t' →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region post (.closed g) := by
  xenter hk
  replace hpre := hdown _ hpre
  obtain ⟨⟨htsp, h14s, h15s, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka, hext,
      hφ, hext_pk, hrt, hroom⟩, hslt, hslot, houtl, hkwl, hkeys, hrbp, hr12, hr13, hjle, hread, hdone,
      hqA, hArt, hrtRD, hrtq1, hq1K, hKq, hds32, hclsLive, houtLive, hkeyLive, hdsLive, hRDrt,
      hRDq1, hRDSA, hshape⟩ := hpre.1
  obtain ⟨hrbx, hdsl, hcanon, hadone⟩ := hpre.2
  have hmemR := hmem
  have hmem0 := hmem
  unfold CMem KMade ReadMadeAt at hmemR
  have hrfacts : (g.RD + 32#64).toNat ≤ g.SA.toNat ∧
      g.RC.toNat + 4 * g.rd.recCls.length ≤ g.q1.toNat ∧
      (Dread.motPosOf g.rd.slots).length < 2 ^ 32 ∧ ∀ c ∈ g.rd.recCls, c < 2 ^ 32 := by
    obtain ⟨_, hh⟩ := ClosedAux.holds_of_sat hmemR
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    exact ClosedAux.pure_of_holds hh
  have hslots : ∃ hp : Heap, (Dread.SlotsReg g.rd.slots g.SA g.M g.RC).holds hp := by
    obtain ⟨_, hh⟩ := ClosedAux.holds_of_sat hmemR
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_left hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨_, hh⟩ := ClosedAux.holds_right hh
    obtain ⟨hp, hh⟩ := ClosedAux.holds_left hh
    exact ⟨hp, hh⟩
  obtain ⟨hpS, hslotsH⟩ := hslots
  have hfits : ∀ sl ∈ g.rd.slots, G4T.MinorSlot.SlotFits sl := ClosedAux.slotsReg_fits hslotsH
  have hSAM : g.SA.toNat ≤ g.M.toNat ∧ g.M.toNat ≤ g.RC.toNat := slotsReg_order hslotsH
  have hgs : g.rd.slots[g.s] = ClassSlot.motive g.key := by
    rw [← hslot]; exact (getElem!_pos g.rd.slots g.s hslt).symm
  obtain ⟨hind32, hlvls32, hnds32, hkds32⟩ : G4T.MinorSlot.SlotFits (ClassSlot.motive g.key) :=
    hgs ▸ hfits _ (List.getElem_mem hslt)
  have hr12' : g.K + BitVec.ofNat 64 (8 * g.kw.length) = s.regs.r12.toBitVec := by
    rw [hr12, hkwl, show 8 * (3 * g.out.length) = 24 * g.out.length from by lia]
  unfold CMem KMade keyArr FrameW SavedW at hmem ⊢
  rw [ConLecheX86.WordArrays.pointsToWords64_append, hr12', words3] at hmem ⊢
  obtain ⟨-, hracc, -, -⟩ := id hacc
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hracc.2.2.2
  have hncls : g.out.length + 1 ≤ nCls g.rd := by
    have e : (ClassRead.classes g.rd.slots).length
        = (ClassRead.classes (g.rd.slots.take (g.s + 1))).length
          + (ClassRead.classes (g.rd.slots.drop (g.s + 1))).length := by
      rw [← List.length_append, ← classes_append, List.take_append_drop]
    have e2 : ClassRead.classes (g.rd.slots.take (g.s + 1))
        = ClassRead.classes (g.rd.slots.take g.s) ++ [g.key] := by
      rw [CbcM.classes_take_succ g.rd.slots hslt, hgs]; rfl
    rw [e2, List.length_append] at e
    show g.out.length + 1 ≤ (ClassRead.classes g.rd.slots).length
    rw [houtl]
    simp only [List.length_cons, List.length_nil] at e
    lia
  have hr8 := ClosedAux.round8_ge (4 * g.key.ds.length)
  have hrl := hroom.le2
  have hrtK : a.rt.toNat ≤ g.K.toNat := Nat.le_trans hrtq1 hq1K
  have hr12N : s.regs.r12.toBitVec.toNat = g.K.toNat + 24 * g.out.length := by
    have hlt : g.K.toNat + 24 * g.out.length < 2 ^ 64 := by
      have := a.rl.isLt; lia
    rw [hr12, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hrd12 : RdOK s.regs.r12.toBitVec 24 := by
    refine RdOK.within_wr hwr ?_
    rw [BitVec.toNat_sub]
    have := a.rt.isLt
    have := s.regs.r12.toBitVec.isLt
    lia
  have hrdA : RdOK g.A (4 * g.key.ds.length) := by
    refine RdOK.within_wr hwr ?_
    rw [BitVec.toNat_sub]
    have := a.rt.isLt
    have := g.A.isLt
    lia
  xrun hk
  case h.h.hf.h =>
    rename_i hlt
    have hjlt : g.j < g.key.ds.length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hlt
      rw [hr13] at hlt
      lia
    have hjds : g.j < g.ds.length := by lia
    have hdj : LiveE g.σ.store (g.ds[g.j]'hjds) := hdsLive _ (List.getElem_mem hjds)
    have hdj32 : (g.ds[g.j]'hjds) < 2 ^ 32 := hds32 _ (List.getElem_mem hjds)
    have hmaplen : (List.map (BitVec.ofNat 32) g.ds).length = g.ds.length := by
      simp only [List.length_map]
    have hdsj : (List.map (BitVec.ofNat 32) g.ds).getD s.regs.r13.toBitVec.toNat 0#32
        = BitVec.ofNat 32 (g.ds[g.j]'hjds) := by
      rw [hr13]
      first
        | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjds]
        | (simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
             List.getElem?_eq_getElem hjds]
           rfl)
    have hwfS : g.σ.store.WF := hrep.1.wf
    have hneedN : a.lo.toNat + (nd + 96 + 144) ≤ t.regs.rsp.toBitVec.toNat := by
      have h := hargs.1.2.2.2.2.2.2.1
      rw [hs0] at h
      exact h
    have htspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 136 := by
      have h : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      have := t.regs.rsp.toBitVec.isLt
      lia
    have hareaT : StackArea a.lo t.regs.rsp.toBitVec := by
      rw [← hs0]; exact hacc.2.2.2
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := hareaT.below (n := 144) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    xstep 3
    xcallK hlb with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      (⟨0, 2 ^ 32 - 1, g.ds[g.j]'hjds⟩ : HlbArgs)⟩ : KArgs T.V HlbArgs) (frame := F1)
    case hmem =>
      try simp only [Reg64s.get64]
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      first | xent
    case h14 =>
      first
        | (show s.regs.r14.toBitVec = a.S; rw [h14s]; exact hS)
        | (rw [h14s]; exact hS)
    case h15 =>
      first
        | (show s.regs.r15.toBitVec = a.B; rw [h15s]; exact hB)
        | (rw [h15s]; exact hB)
    case hregs =>
      refine ⟨?_, ?_, ?_, hdj⟩
      · first | rfl | (simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
      · first | rfl | (simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
      ·
        rw [hdsj]
        show (BitVec.setWidth 64 (BitVec.ofNat 32 (g.ds[g.j]'hjds))).toNat = g.ds[g.j]'hjds
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdj32,
          Nat.mod_eq_of_lt (Nat.lt_trans hdj32 (by decide))]
    case hrep => first | exact hrep
    case hn => first | exact Nat.le_trans hφ hargs.1.2.2.2.2.1
    case htop => first | exact Nat.le_trans hφ hargs.1.2.2.2.2.1
    case hlo => first | exact hargs.1.2.2.2.2.2.1
    case hneed =>
      first
        | (show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia)
    case hacc => first | exact hka
    case hxacc => first | trivial
    case harea => first | exact harea'
    case hal =>
      first | exact hal | (show s.regs.rsp.toBitVec.toNat % 16 = 0; lia)
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (hend_of hg' ?_ ?_ hkept ?_))
      · first | (rw [F7.callEntry_r14]; exact h14s)
      · first | (rw [F7.callEntry_r15]; exact h15s)
      · first | (exact endAny hm' (by xent))
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hrunL : (hasLooseBVarInH 0 (2 ^ 32 - 1) (g.ds[g.j]'hjds)).run g.σ
          = .ok (decide (0 < bvP g.σ.store (g.ds[g.j]'hjds)), g.σ) :=
        hlbRun (by decide) (ConLecheX86.F2.Prove.F11.StreamClosed.lbi_zero hwfS hdj)
      have hvσ : v = decide (0 < bvP g.σ.store (g.ds[g.j]'hjds)) ∧ σ1 = g.σ := by
        have e := hM1.symm.trans hrunL
        simp only [Except.ok.injEq, Prod.mk.injEq] at e
        exact e
      have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
      have hgeoA1 : IGeom T a.x x1 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
      have hext1_pk' : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store g.σ.store g.x.img x1.img := by
        have e := hvσ.2; subst e; exact hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xstep 2
      case h.hf =>
        rename_i hzr
        have hvf : v = false := by
          first | exact ConLecheX86.F2.Prove.F11.StreamClosed.b_false hres1 hzr
        have hbp : bvP g.σ.store (g.ds[g.j]'hjds) = 0 := by
          have h := hvσ.1
          rw [hvf] at h
          have h2 := of_decide_eq_false h.symm
          lia
        have hbv0 : bvAns g.σ.store (g.ds[g.j]'hjds) = 0 := bvAns_eq_zero hwfS hdj hbp
        xstep 2
        xcallI hfr with (⟨a.S, a.B, a.fe, x1, g.σ, φ1, a.lo, a.lim, a.rb, g.rt, a.rl,
          (⟨g.ds[g.j]'hjds⟩ : E1)⟩ : IArgs T E1) (frame := F2)
        case hmem =>
          try simp only [Reg64s.get64]
          delta IAt
          dsimp only
          first | xent
        case h14 =>
          first
            | (show s.regs.r14.toBitVec = a.S; rw [h14s]; exact hS)
            | (rw [h14s]; exact hS)
        case h15 =>
          first
            | (show s.regs.r15.toBitVec = a.B; rw [h15s]; exact hB)
            | (rw [h15s]; exact hB)
        case hregs =>
          refine ⟨?_, ?_⟩
          · rw [hdsj]
            show (BitVec.setWidth 64 (BitVec.ofNat 32 (g.ds[g.j]'hjds))).toNat = g.ds[g.j]'hjds
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdj32,
              Nat.mod_eq_of_lt (Nat.lt_trans hdj32 (by decide))]
          · first | exact hdj | (rw [← hvσ.2]; exact hdj)
        case hrep =>
          first | (rw [← hvσ.2]; exact hrep1) | exact hrep1
        case htop =>
          first
            | exact Nat.le_trans hφ1 (Nat.le_trans hφ hargs.1.2.2.2.2.1)
        case hlo => first | exact hargs.1.2.2.2.2.2.1
        case hneed =>
          first
            | (show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia)
        case hroom => first | exact hroom
        case hacc => first | exact hka1
        case hracc => first | exact hracc.mono hrt hroom.le2
        case hxacc => first | trivial
        case harea => first | exact harea'
        case hal =>
          first | exact hal | (show s.regs.rsp.toBitVec.toNat % 16 = 0; lia)
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (hend_of hg' ?_ ?_ hkept ?_))
          · first | (rw [F7.callEntry_r14]; exact h14s)
          · first | (rw [F7.callEntry_r15]; exact h15s)
          · first | (exact endAny hm' (by xent))
        case hret =>
          intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          have hM2' : @fvarB RState T.I coreWalkFuel (g.ds[g.j]'hjds) g.σ = .ok (v2, σ2) := hM2
          have hnP32 : a.a.p.nP < 2 ^ 32 := by
            first
              | (obtain ⟨-, -, -, -, -, -, -, -, -, -, hnp1, hnp2, -⟩ := hargs.1.2.2.1
                 lia)
          delta IAt
          dsimp only
          have hrd88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := by
            first
              | (rw [show s.regs.rsp.toBitVec + 88#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 from by
                   rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                 refine (hareaT.guard (slack := 48) (by lia)).1.within ?_
                 rw [BitVec.sub_self, BitVec.toNat_zero]
                 lia)
          xstep 2
          all_goals first
            | (xend
               refine hend ConLecheX86.Prove.Exit.GiveUp.reject ?_ ?_ ?_ ?_ ?_
               · first | rfl | exact h14s
               · first | rfl | exact h15s
               · first | rfl | exact hdf
               · first | exact hkept | assumption
               · first
                 | exact endAny hm (by xent)
                 | (have h1 := any_frame hm
                    repeat (replace h1 := any_absorb h1)
                    exact h1))
            | (rename_i hle
               have hvle : v2 ≤ a.a.p.nP := by
                 first
                   | (have hv2 : s2.regs.rax.toBitVec.toNat = v2 := hres2
                      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
                        BitVec.toNat_ofNat] at hle
                      lia)
                   | (have hv2 : _ = v2 := hres2
                      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
                        BitVec.toNat_ofNat] at hle hv2
                      lia)
               have hbrun : @bvarB RState T.I coreWalkFuel (g.ds[g.j]'hjds) g.σ
                   = .ok (bvAns g.σ.store (g.ds[g.j]'hjds), g.σ) :=
                 by
                   have h := @ConLecheX86.F2.Prove.F11.StreamClosed.bvarB_run RState T.I g.σ
                     (by rw [T.store_eq]; exact hwfS) (g.ds[g.j]'hjds)
                     (by rw [T.store_eq]; exact hdj) hdj32
                   rw [T.store_eq] at h
                   exact h
               rw [hbv0] at hbrun
               have hct : closedTest T a.a.p.nP (g.ds[g.j]'hjds) g.σ = .ok (true, σ2) := by
                 unfold closedTest
                 first | rw [RM.bind_ok hbrun] | skip
                 first | simp only [bne_self_eq_false, Bool.false_eq_true, if_false] | skip
                 first | rw [RM.bind_ok hM2'] | skip
                 first | (simp only [hvle, decide_true]; try rfl) | skip
                 try rfl
               have hr13s : (s.regs.r13.toBitVec + 1#64).toNat = g.j + 1 := by
                 rw [BitVec.toNat_add, BitVec.toNat_ofNat, hr13]
                 have := s.regs.r13.toBitVec.isLt
                 lia
               xrun hk
               xcut (.closed { g with j := g.j + 1, σ := σ2, x := x2, φ := φ2, rt := rt2 })
               · refine hup_closed _ _ ?_
                 dsimp only [cuts]
                 refine ⟨⟨?_, hslt, hslot, houtl, hkwl, hkeys, hrbp, hr12, ?_, ?_, hread, hdone,
                   hqA, ?_, hrtRD, hrtq1, hq1K, hKq, hds32, ?_, ?_, ?_, ?_, hRDrt, hRDq1, hRDSA,
                   hshape⟩, hrbx, hdsl, hcanon, ?_⟩
                 · exact ⟨htsp, h14s, h15s, by first | rfl | exact hdf, hkept, hS, hB,
                     ⟨s0, hs0, hargs, hacc⟩, hal, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeoA1 hgeo2,
                     hka2, hext.trans hext2, Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk
                       (ConLecheX86.F2.Prove.F7.KPadsKept.trans (a := g.σ.store) (b := g.σ.store)
                         ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩ hext2 hext1_pk' hext2_pk)),
                     Nat.le_trans hrt hrt2, hroom2⟩
                 · exact hr13s
                 · show g.j + 1 ≤ g.key.ds.length
                   lia
                 · have hrt2' : g.rt.toNat ≤ rt2.toNat := hrt2
                   show g.A.toNat + round8 (4 * g.key.ds.length) ≤ rt2.toNat
                   lia
                 · exact fun ky hky => keyLiveExt hext2 (hclsLive ky hky)
                 · exact fun ky hky => keyLiveExt hext2 (houtLive ky hky)
                 · exact keyLiveExt hext2 hkeyLive
                 · exact fun d hd => (hdsLive d hd).ext hext2
                 · exact CbcM.ADone.step hjds hadone hct
               ·
                 show m ⊨ _
                 unfold CMem KMade keyArr FrameW SavedW
                 dsimp only
                 rw [ConLecheX86.WordArrays.pointsToWords64_append, hr12', words3]
                 first
                   | (rw [show rt2.toNat - g.A.toNat - 4 * g.key.ds.length
                           = rt2.toNat - (g.A + BitVec.ofNat 64 (4 * g.key.ds.length)).toNat from by
                         rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                         have := a.rl.isLt
                         lia,
                       ← regionJoin (u := g.A + BitVec.ofNat 64 (4 * g.key.ds.length)) (m := g.rt)
                         (P := rt2)
                         (by
                           rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                           have := a.rl.isLt
                           lia) hrt2,
                       show g.rt.toNat - (g.A + BitVec.ofNat 64 (4 * g.key.ds.length)).toNat
                           = g.rt.toNat - g.A.toNat - 4 * g.key.ds.length from by
                         rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                         have := a.rl.isLt
                         lia]
                      first | xsep hm | (exact SepProp.Satisfies.mono (by xent) hm))
               · show (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG
                     + (g.key.ds.length - (g.j + 1)) + 1
                   < (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG
                     + (g.key.ds.length - g.j) + 1
                 lia)
      all_goals
        (xend
         refine hend ConLecheX86.Prove.Exit.GiveUp.reject ?_ ?_ ?_ ?_ ?_
         · first | rfl | exact h14s
         · first | rfl | exact h15s
         · first | rfl | exact hdf
         · first | exact hkept | assumption
         · first
           | exact endAny hm (by xent)
           | (have h1 := any_frame hm
              repeat (replace h1 := any_absorb h1)
              exact h1))
  case ht.h.h.h =>
    rename_i hge
    have hjn : g.j = g.key.ds.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at hge
      rw [hr13] at hge
      lia
    have hjd : g.j = g.ds.length := by lia
    have hall : g.ds.allM (closedTest T a.a.p.nP) g.σ3 = .ok (true, g.σ) := by
      rw [hjd] at hadone
      exact CbcM.ADone.last hadone
    have hcanon2 : @classKeyCanonF2 RState T.I a.a.params g.key g.σ2
        = .ok ({g.key with ds := g.ds}, g.σ3) := by
      unfold classKeyCanonF2
      show (do let ds ← g.key.ds.mapM (@targetCanonParamsF2 RState T.I a.a.params) g.σ2; _) = _
      rw [hcanon]
      rfl
    have hkey : @classKeyOfF2 RState T.I a.a.p.nP a.a.params g.key g.σ2
        = .ok ({g.key with ds := g.ds}, g.σ) := by
      rw [classKeyOf_eq]
      show (do let k2 ← @classKeyCanonF2 RState T.I a.a.params g.key g.σ2; _) = _
      rw [hcanon2]
      show (do let closed ← g.ds.allM (closedTest T a.a.p.nP) g.σ3; _) = _
      rw [hall]
      rfl
    have e2 : ClassRead.classes (g.rd.slots.take (g.s + 1))
        = ClassRead.classes (g.rd.slots.take g.s) ++ [g.key] := by
      rw [CbcM.classes_take_succ g.rd.slots hslt, hgs]; rfl
    have e3 : ClassRead.classes g.rd.slots
        = ClassRead.classes (g.rd.slots.take g.s) ++ [g.key]
          ++ ClassRead.classes (g.rd.slots.drop (g.s + 1)) := by
      rw [← e2, ← classes_append, List.take_append_drop]
    have hncls' : g.out.length + 1 ≤ (ClassRead.classes g.rd.slots).length := hncls
    have hob : g.out.length < (ClassRead.classes g.rd.slots).length := by lia
    have hcls : (ClassRead.classes g.rd.slots)[g.out.length]'hob = g.key := by
      rw [List.getElem_of_eq e3 hob,
        List.getElem_append_left (show g.out.length
          < (ClassRead.classes (g.rd.slots.take g.s) ++ [g.key]).length from by
            simp only [List.length_append, List.length_cons, List.length_nil]; lia),
        List.getElem_append_right (show (ClassRead.classes (g.rd.slots.take g.s)).length
          ≤ g.out.length from by lia)]
      simp [houtl]
    have hdone2 : CbcM.MDone (@classKeyOfF2 RState T.I a.a.p.nP a.a.params)
        (ClassRead.classes g.rd.slots) g.σ1 (g.out.length + 1)
        (g.out ++ [{g.key with ds := g.ds}]) g.σ :=
      CbcM.MDone.step (by lia) hdone (by rw [hcls]; exact hkey)
    have hlenk : (g.out ++ [{g.key with ds := g.ds}]).length = g.out.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    xcut (.slot ⟨g.rd, g.RD, g.SA, g.M, g.RC, g.q1, g.K,
      g.kw ++ [BitVec.ofNat 64 g.key.ind ||| BitVec.ofNat 64 g.key.lvls <<< 32, g.A,
        BitVec.ofNat 64 g.key.ds.length],
      g.out ++ [{g.key with ds := g.ds}], g.s + 1, g.σ1, g.σ, g.x, g.φ, g.rt⟩)
    · refine hup_slot _ _ ?_
      dsimp only [cuts]
      unfold SlotRegs
      dsimp only
      refine ⟨⟨?_, by lia, ?_, ?_, ?_, ?_, ?_, hread, ?_, hrtRD, hrtq1, hq1K,
        by lia, hclsLive, ?_, hRDrt, hRDq1, hRDSA, ?_⟩, ?_⟩
      · exact ⟨htsp, h14s, h15s, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
          hext, hφ, hext_pk, hrt, hroom⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, e2, houtl]
      · simp only [List.length_append, List.length_cons, List.length_nil, hkwl]
        lia
      · exact keysOK_snoc hkeys _ g.A g.key.ds.length hdsl.symm hind32 hlvls32 (by show g.ds.length < 2 ^ 32; lia)
      · show (s.regs.rbp.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        have := s.regs.rbp.toBitVec.isLt
        lia
      · show s.regs.r12.toBitVec + 24#64 = _
        rw [hr12, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_cons,
          List.length_nil]
        lia
      · rw [hlenk]; exact hdone2
      · intro ky hky
        rcases List.mem_append.mp hky with h | h
        · exact houtLive ky h
        · have hk2 : ky = {g.key with ds := g.ds} := by simpa using h
          subst hk2
          exact ⟨hkeyLive.1, hkeyLive.2.1, hdsLive⟩
      · rw [e2]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]
          rw [hshape.1]
        · simp only [List.map_append, List.map_cons, List.map_nil]
          rw [hshape.2.1]
        · simp only [List.map_append, List.map_cons, List.map_nil]
          rw [hshape.2.2, hdsl]
      · show s.regs.rbx.toBitVec + 24#64 = _
        rw [hrbx, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
    ·
      show m ⊨ _
      unfold CMem SMade keyArr FrameW SavedW
      rw [ConLecheX86.WordArrays.pointsToWords64_append, hr12', words3]
      refine SepProp.Satisfies.mono ?_ hm
      refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left ?_))))))))
      refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))
      refine entails_trans ?_ (keySegs_snoc _ _ _ _ g.kw g.out _ g.q g.rt hkwl)
      refine sepConj_mono_right ?_
      refine entails_trans ?_ (sepExists_intro g.rt)
      refine entails_trans ?_ (pure_intro ⟨hqA,
        by show g.A.toNat + round8 (4 * g.ds.length) ≤ g.rt.toNat; rw [hdsl]; exact hArt, hds32⟩)
      rw [hdsl]
      rw [show 4 * (g.key.ds.length - g.key.ds.length) = 0 from by lia, memRegion_zero]
      refine sepConj_mono_right (sepConj_mono_right ?_)
      rw [emp_sepConj]
      have hk0 : (emp : SepProp) ⊢ keySegs [] [] g.rt g.rt := by
        show (emp : SepProp) ⊢ ⌜g.rt = g.rt⌝
        have h := pure_intro (P := (emp : SepProp)) (rfl : g.rt = g.rt)
        rwa [sepConj_emp] at h
      refine entails_trans ?_ (sepConj_mono_right hk0)
      rw [sepConj_emp]
      exact entails_refl _
    · have h1 : g.rd.slots.length - g.s = (g.rd.slots.length - (g.s + 1)) + 1 := by lia
      show (a.a.p.k + 1) * BIG + (g.rd.slots.length - (g.s + 1)) * BIG + (BIG - 1) <
        (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (g.key.ds.length - g.j) + 1
      have h2 : (g.rd.slots.length - g.s) * BIG
          = (g.rd.slots.length - (g.s + 1)) * BIG + BIG := by
        rw [h1, Nat.add_mul, Nat.one_mul]
      rw [h2]
      lia

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
