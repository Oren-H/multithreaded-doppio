import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.Compose.Bridge.Ovl
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- A generated recursor (`OUT`'s entries). -/
abbrev GE := CValH × TargetMajor × List Handle

/-! ## The model, one push at a time -/

section Model

/-- The rows the pushes displace do not change the view. -/
theorem crb_fst (p : BlockShape) (m : Nat) (gs : List GE) (fe : EnvV) (pv pv' : List (Handle × Option CInfoH)) :
    (consBlockRecsBareTemp p m gs fe pv).1 = (consBlockRecsBareTemp p m gs fe pv').1 := by
  induction gs generalizing m fe pv pv' with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨cvF2, _, _⟩ := g
    exact ih (m + 1) _ _ _

theorem crb_snd_length (p : BlockShape) (m : Nat) (gs : List GE) (fe : EnvV)
    (pv : List (Handle × Option CInfoH)) :
    (consBlockRecsBareTemp p m gs fe pv).2.length = pv.length + gs.length := by
  induction gs generalizing m fe pv with
  | nil => simp only [consBlockRecsBareTemp, List.length_nil, Nat.add_zero]
  | cons g gs ih =>
    obtain ⟨cvF2, _, _⟩ := g
    simp only [consBlockRecsBareTemp]
    rw [ih (m + 1) _ (pv ++ [(cvF2.name, none)])]
    simp only [List.length_append, List.length_cons, List.length_nil]
    lia

/-- The recursor pushed for entry `m`. -/
def recAt (p : BlockShape) (m : Nat) (g : GE) : CInfoH :=
  .recInfo g.1 (p.majorIdxAt m) (p.rulePrefixAt m) false []

/-- After `i` pushes: the view of the whole is the view of the rest pushed from `fe`. -/
def Done (p : BlockShape) (gs : List GE) (fe0 : EnvV) (i : Nat) (fe : EnvV) : Prop :=
  (consBlockRecsBareTemp p 0 gs fe0 []).1 = (consBlockRecsBareTemp p i (gs.drop i) fe []).1

theorem Done.zero (p : BlockShape) (gs : List GE) (fe0 : EnvV) : Done p gs fe0 0 fe0 := by
  simp only [Done, List.drop_zero]

theorem Done.step {p : BlockShape} {gs : List GE} {fe0 fe : EnvV} {i : Nat} (hi : i < gs.length)
    (hd : Done p gs fe0 i fe) : Done p gs fe0 (i + 1) (fe.pushOvl (recAt p i gs[i])) := by
  unfold Done at hd ⊢
  rw [hd, List.drop_eq_getElem_cons hi]
  exact crb_fst p (i + 1) _ _ _ _

theorem Done.last {p : BlockShape} {gs : List GE} {fe0 fe : EnvV} (hd : Done p gs fe0 gs.length fe) :
    (consBlockRecsBareTemp p 0 gs fe0 []).1 = fe := by
  rw [hd, List.drop_length]; rfl

end Model

/-! ## Small facts -/

/-- A copy of a record of the chunks is one with the chunks (`ro_take`, `ro_give`). -/
theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    (ROCells R ∗ (a ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro_give h hh x, fun x => ro_take h hh x⟩)

theorem roAcc_mem [XHost] {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

theorem roAcc_rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by lia)

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

/-- **The frame of the entry**: the 5 words below `r` (four pushes, the pad), the area below them. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 40 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 40`), split in six. -/
theorem frame5s {lo p : BitVec 64} (h : lo.toNat + 40 ≤ (p + 40#64).toNat) :
    memRegion lo ((p + 40#64).toNat - lo.toNat) = memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗
      (memRegion (p + 16#64) 8 ∗ (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗
        memRegion lo (p.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : p + 40#64 - 8#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 40#64 - 16#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 40#64 - 24#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 40#64 - 32#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 40#64 - 40#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-- A word list is owned bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; lia
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; lia
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- An address plus two offsets. -/
theorem ofs_add (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- A callee whose model is `pure ()` leaves the model state as it was. -/
theorem pure_ok' {v : Unit} {σ σ' : RState} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  change Except.ok ((), σ) = Except.ok (v, σ') at h
  cases h; rfl

/-- The low half of a word after the two 32-bit stores `movl u, 0(..)`, `movl v, 4(..)`: `u`. -/
theorem putW2_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  lia

/-- The high half of that word: `v`. -/
theorem putW2_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  lia

theorem lo32_desc (d0 w : BitVec 64) (rest : List (BitVec 64)) (u v : BitVec 32) :
    (lo32 (d0 :: putW (putW w 0 .W32 u) 4 .W32 v :: rest) 1).toNat = u.toNat := putW2_lo w u v

theorem hi32_desc (d0 w : BitVec 64) (rest : List (BitVec 64)) (u v : BitVec 32) :
    (hi32 (d0 :: putW (putW w 0 .W32 u) 4 .W32 v :: rest) 1).toNat = v.toNat := putW2_hi w u v

/-- The stored records' major index and rule prefix fit in 32 bits (0 past the stored records). -/
theorem mi_rp_lt {R : RO} {b : BitVec 64} {p : BlockShape}
    (hRs : ∀ j (hj : j < p.recs.length), RsIn R (b + BitVec.ofNat 64 (48 * j)) p.recs[j]) (i : Nat) :
    p.majorIdxAt i < 2 ^ 32 ∧ p.rulePrefixAt i < 2 ^ 32 := by
  by_cases hin : i < p.recs.length
  · obtain ⟨e, rw, -, -, -, hmi, hrp, -, -, -, -⟩ := hRs i hin
    have hs : p.recs[i]? = some p.recs[i] := List.getElem?_eq_getElem hin
    have hmi' : (lo32 e 1).toNat = p.recs[i].mI := hmi
    have hrp' : (hi32 e 1).toNat = p.recs[i].rP := hrp
    simp only [BlockShape.majorIdxAt, BlockShape.rulePrefixAt, hs]
    rw [← hmi', ← hrp']
    exact ⟨BitVec.isLt _, BitVec.isLt _⟩
  · have hn : p.recs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hin)
    simp only [BlockShape.majorIdxAt, BlockShape.rulePrefixAt, hn]
    all_goals decide

/-- The low half zero-extended, or the high half shifted back: the word. -/
theorem pack_eq (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) ||| BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) <<< 32)
      = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, hi]
  · have h2 : i - 32 < 32 := by lia
    have h3 : 32 + (i - 32) = i := by lia
    simp [h, h2, hi, h3, show i - 32 < 64 by lia]

/-- A word is its low half and its high half. -/
theorem toNat_lohi (w : BitVec 64) :
    w.toNat = (BitVec.setWidth 32 w).toNat + 2 ^ 32 * (BitVec.setWidth 32 (w >>> 32)).toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  lia

/-- A decrement of a nonzero word. -/
theorem dec_toNat {x : BitVec 64} {k : Nat} (h : x.toNat = k + 1) : (x - 1#64).toNat = k := by
  have := x.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

/-- A pure fact in the records a callee made (`A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F`, the call rule's `IAt`). -/
theorem sat_pure_in4 {φ : Prop} {A B C D E G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E) ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure_in4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_in4 hm; h hφ m hm'

/-- A pure fact at the end of a callee's records (`A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F`). -/
theorem sat_pure_r4 {φ : Prop} {A B C D G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ D ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure_r4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ D ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_r4 hm; h hφ m hm'

/-- Eight owned bytes are a word. -/
theorem region8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  intro h hh
  rw [memRegion_holds (by decide)] at hh
  obtain ⟨bs, hbl, rfl⟩ := hh
  obtain ⟨w, hw⟩ := bytesW_W64_surj bs hbl
  refine ⟨w, ?_⟩
  show (a ↦₆₄ w).holds _
  rw [pointsTo64_eq, ← bytesW_W64, hw]
  exact pointsToBytes_holds.mpr ⟨by lia, rfl⟩

/-- `8 n` owned bytes are `n` words. -/
theorem region_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by lia, memRegion_split a 8 _ (by lia)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := region8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by lia) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

/-- **The descriptor's 64 bytes as eight words** (any), for the stores. -/
theorem wpS_desc_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {a : BitVec 64}
    (h : ∀ ws : List (BitVec 64), ws.length = 8 → wpS p Q E s (Satisfies (A ∗ (a ↦₆₄* ws) ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ memRegion a 64 ∗ F)) := by
  intro m hm
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (region_words a 8 (by decide)))) hm
  obtain ⟨hh, ⟨h1, h2, hd, rfl, hA, ⟨h3, h4, hd', rfl, ⟨ws, hws⟩, hF⟩⟩, hk⟩ := hm'
  dsimp only at hws
  rw [pure_sepConj] at hws
  exact h ws hws.1 m ⟨_, ⟨h1, _, hd, rfl, hA, ⟨h3, h4, hd', rfl, hws.2, hF⟩⟩, hk⟩

/-- `wpS_desc_words` with the eight words named (the stores then act on a literal list). -/
theorem wpS_desc_words8 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {a : BitVec 64}
    (h : ∀ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      wpS p Q E s (Satisfies (A ∗ (a ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ memRegion a 64 ∗ F)) :=
  wpS_desc_words (fun ws hws => match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => h w0 w1 w2 w3 w4 w5 w6 w7)

/-- **Two records of the chunks at one address agree on their first word** (the bytes are one). -/
theorem ro_agree0 {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} (he : InRO R a e) (he' : InRO R a e')
    (h0 : 0 < e.length) (h0' : 0 < e'.length) {F : SepProp} {m : Mem 64} (hm : m ⊨ ROCells R ∗ F) :
    e.getD 0 0#64 = e'.getD 0 0#64 := by
  have hm1 : m ⊨ (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F)) := by
    refine Satisfies.mono ?_ hm
    refine SepProp.entails_trans (sepConj_mono_left (ro_take he)) ?_
    refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take he'))) ?_
    xent
  have hk0 : (a - a).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have r1 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e) (off := 0)
    (SepProp.entails_refl _) hk0 rfl h0
  have r2 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e') (off := 0)
    (F := (a ↦₆₄ᵣ* e) ∗ (ROCells R ∗ F)) (by xent) hk0 rfl h0'
  obtain ⟨i1, h1, e1⟩ := r1 m hm1
  obtain ⟨i2, h2, e2⟩ := r2 m hm1
  rw [h1] at h2
  cases h2
  exact e1.symm.trans e2

/-! ## The records -/

/-- The body of `RecsIn` at the SHAPE words `shw` and the OUT words `ow`. -/
def RecsAt (R : RO) (sh o : BitVec 64) (rcs : List RecShape) (gs : List GE) (shw ow : List (BitVec 64)) : Prop :=
  InRO R sh shw ∧ shw.length = 9 ∧ (lo32 shw 1).toNat = rcs.length ∧
    (∀ j (hj : j < rcs.length), RsIn R (shw.getD 8 0#64 + BitVec.ofNat 64 (48 * j)) rcs[j]) ∧
    InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ (ow.getD 0 0#64).toNat = gs.length ∧
    ∀ j (hj : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j]

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The ghost of a cut after `i` pushes: the view, the image, the fuel word, the room's top. -/
structure G where
  i : Nat
  fe : EnvV
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T) | c3 (g : G T) | step (g : G T) | done (g : G T)

theorem bumpN_succ (n : Nat) (σ : RState) :
    Nat.repeat T.I.bumpGen (n + 1) σ = T.I.bumpGen (Nat.repeat T.I.bumpGen n σ) := rfl

theorem bumpN_store (n : Nat) (σ : RState) : (Nat.repeat T.I.bumpGen n σ).store = σ.store := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (T.I.bumpGen (Nat.repeat T.I.bumpGen n σ)).store = σ.store
    rw [T.bumpGen_eq]
    exact ih

/-- The registers and the ghost at every cut but the entry, after `g.i` pushes (`rbx` the OE entry `g.i`, `r12` the
RS entry `min g.i nR`, `r13` the stored records left). -/
def Regs (nd : Nat) (shw : List (BitVec 64)) (a : IArgs T CrbA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.o + BitVec.ofNat 64 (8 + 32 * g.i) ∧
    s.regs.r12.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * min g.i a.a.p.recs.length) ∧
    s.regs.r13.toBitVec.toNat = a.a.p.recs.length - g.i ∧ g.i ≤ a.a.gs.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (crbIC T nd).args a s0 ∧ (crbIC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Done a.a.p a.a.gs a.fe g.i g.fe ∧ KRep T.V g.fe g.x (Nat.repeat T.I.bumpGen g.i a.σ) ∧
    IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store (Nat.repeat T.I.bumpGen g.i a.σ).store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The frame's words, the chunks and BLOCK, the reduction state, the room at `g.rt`, the stack area below, the
caller's frame (the room's used part apart). -/
def FrameB (a : IArgs T CrbA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    ROCells a.a.R ∗ a.a.b.cells ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def FrameM (a : IArgs T CrbA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ FrameB T a R ra t s g

def FrameC (a : IArgs T CrbA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  memRegion a.rt (s.regs.rax.toBitVec.toNat - a.rt.toNat) ∗ memRegion s.regs.rax.toBitVec 64 ∗
    FrameB T a R ra t s g

/-- The descriptor's word 3 of entry `m`. -/
def d3 (p : BlockShape) (m : Nat) : Nat := p.majorIdxAt m + 2 ^ 32 * p.rulePrefixAt m

def cuts (nd : Nat) (shw _ow : List (BitVec 64)) (a : IArgs T CrbA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_cons_recs_bare"
    | .loop _ => "ib_cons_recs_bare__loop"
    | .c3 _ => "ib_cons_recs_bare__c3"
    | .step _ => "ib_cons_recs_bare__step"
    | .done _ => "ib_cons_recs_bare__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (crbIC T nd).args a s ∧ (crbIC T nd).acc a s
    | .loop g => fun s => Regs T nd shw a t s g ∧ g.i < a.a.gs.length ∧
        s.regs.rbp.toBitVec.toNat = a.a.gs.length - g.i
    | .c3 g => fun s => Regs T nd shw a t s g ∧ g.i < a.a.gs.length ∧
        s.regs.rbp.toBitVec.toNat = a.a.gs.length - g.i ∧
        s.regs.rax.toBitVec.toNat + 64 = g.rt.toNat ∧ a.rt.toNat ≤ s.regs.rax.toBitVec.toNat ∧
        s.regs.rdx.toBitVec.toNat = d3 a.a.p g.i
    | .step g => fun s => Regs T nd shw a t s g ∧ 0 < g.i ∧
        s.regs.rbp.toBitVec.toNat = a.a.gs.length - g.i + 1
    | .done g => fun s => Regs T nd shw a t s g ∧ g.i = a.a.gs.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((crbIC T nd).pre a t.noMem ∗ R))
    | .loop g | .step g | .done g => fun s => SepProp.Satisfies (FrameM T a R ra t s g)
    | .c3 g => fun s => SepProp.Satisfies (FrameC T a R ra t s g)
  meas
    | .entry => fun _ => 3 * a.a.gs.length + 3
    | .loop g => fun _ => 3 * (a.a.gs.length - g.i) + 2
    | .c3 g => fun _ => 3 * (a.a.gs.length - g.i) + 1
    | .step g => fun _ => 3 * (a.a.gs.length - g.i) + 3
    | .done _ => fun _ => 0

theorem regs0 {nd : Nat} {shw : List (BitVec 64)} {a : IArgs T CrbA} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s'.df = false)
    (hkept : Kept t s') (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hargs : (crbIC T nd).args a s)
    (hacc : (crbIC T nd).acc a s) (hnR : (lo32 shw 1).toNat = a.a.p.recs.length)
    (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (h2 : s'.regs.rbx.toBitVec = s.regs.rsi.toBitVec + 8#64)
    (h3 : s'.regs.r12.toBitVec = shw.getD 8 0#64)
    (h4 : s'.regs.r13.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0)))
    (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) :
    Regs T nd shw a t s' ⟨0, a.fe, a.x, a.φ, a.rt⟩ := by
  obtain ⟨-, -, -, -, h14, h15⟩ := hsaved
  obtain ⟨hS, hB, ⟨-, hsi, -, -, -⟩, hrep, -, -, -, hroom⟩ := id hargs
  obtain ⟨hka, -, -, -⟩ := id hacc
  refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, h5.trans h14, h6.trans h15, hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
    hsp ▸ hal, Done.zero _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩
  · rw [← hsp, h1]; exact (BitVec.sub_add_cancel _ _).symm
  · rw [h2, hsi]; rfl
  · rw [h3]; simp
  · rw [h4, BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), Nat.sub_zero]
    exact hnR
  · rw [← h14]; exact hS
  · rw [← h15]; exact hB

omit [XHost] in
theorem mem0 {shw ow : List (BitVec 64)} {a : IArgs T CrbA} {R : SepProp} {ra : Int64} {t s s' : MachineData}
    {m : DataMem} (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hinS : InRO a.a.R s.regs.rdi.toBitVec shw)
    (hinO : InRO a.a.R s.regs.rsi.toBitVec ow)
    (hm : m ⊨ (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
        (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
          (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
              s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                (KCells T.V a.S a.B a.x ∗
                    KnotWords a.S a.lim a.φ false ∗
                      IbRoom a.S a.rb a.rt a.rl ∗
                        (((ROCells a.a.R ∗ s.regs.rsi.toBitVec ↦₆₄ᵣ* ow) ∗ s.regs.rdi.toBitVec ↦₆₄ᵣ* shw) ∗
                            a.a.b.cells) ∗
                          memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                            memRegion a.lo ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat)) ∗ R) :
    m ⊨ FrameM T a R ra t s' ⟨0, a.fe, a.x, a.φ, a.rt⟩ := by
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
  rw [ro_eq hinO, ro_eq hinS, hbx, hbp, h12, h13] at hm
  delta FrameM FrameB
  dsimp only
  rw [h1]
  have e1 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have e2 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, Nat.sub_self, memRegion_zero]
  xsep hm

theorem regs_mv {nd : Nat} {shw : List (BitVec 64)} {a : IArgs T CrbA} {t s s' : MachineData} {g g' : G T}
    (hr : Regs T nd shw a t s g) (h1 : s'.regs.rsp = s.regs.rsp)
    (h2 : s'.regs.rbx.toBitVec = a.a.o + BitVec.ofNat 64 (8 + 32 * g'.i))
    (h3 : s'.regs.r12.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * min g'.i a.a.p.recs.length))
    (h4 : s'.regs.r13.toBitVec.toNat = a.a.p.recs.length - g'.i) (hi : g'.i ≤ a.a.gs.length)
    (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hdone : Done a.a.p a.a.gs a.fe g'.i g'.fe)
    (hrep1 : KRep T.V g'.fe g'.x (Nat.repeat T.I.bumpGen g'.i a.σ)) (hgeo1 : IGeom T g.x g'.x)
    (hka1 : KAcc T.V a.S a.B g'.x)
    (hφ1 : g'.φ ≤ g.φ) (hφ1_pk : ConLecheX86.F2.Prove.F7.KPadsKept (Nat.repeat T.I.bumpGen g.i a.σ).store (Nat.repeat T.I.bumpGen g'.i a.σ).store g.x.img g'.x.img)
    (hrt1 : g.rt.toNat ≤ g'.rt.toNat) (hroom1 : IbRoomOK a.rb g'.rt a.rl) :
    Regs T nd shw a t s' g' := by
  obtain ⟨htsp, -, -, -, -, h14, h15, -, -, hS, hB, hs0, hal, -, -, hgeo, -, hφ, hpk, hrt, -⟩ := hr
  exact ⟨by rw [h1]; exact htsp, h2, h3, h4, hi, h5.trans h14, h6.trans h15, hdf, hkept, hS, hB, hs0, hal, hdone,
    hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, Nat.le_trans hφ1 hφ,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans (by simp only [bumpN_store]; exact ConLecheX86.Model.Store.Ext.refl _) (by simp only [bumpN_store]; exact ConLecheX86.Model.Store.Ext.refl _) hpk hφ1_pk, Nat.le_trans hrt hrt1, hroom1⟩

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 48 ≤ 48 + nd) (shw ow : List (BitVec 64))
    (a : IArgs T CrbA) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.p.recs a.a.gs shw ow) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T nd shw ow a R ra t).Region ((crbIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, -, -, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have hxa' : ROAcc a.a.R := hxa.1
  have hrdS := roAcc_rd hxa' hinS
  have hrdO := roAcc_rd hxa' hinO
  rw [← hdi] at hinS hrdS
  rw [← hsi] at hinO hrdO
  have hl9 : 8 < shw.length := by lia
  have hl1 : 0 < ow.length := by lia
  simp only [crbIC]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame5 h40, ← ro_eq hinS, ← ro_eq hinO]
  xrun hk
  ·
    have hz : ow.getD 0 0#64 = 0#64 := by assumption
    have hz' : a.a.gs.length = 0 := by rw [← hnG, hz]; rfl
    xcut (.done ⟨0, a.fe, a.x, a.φ, a.rt⟩)
    · exact ⟨regs0 T hsp hsaved hdf hkept hal hargs hacc hnR rfl rfl rfl rfl rfl rfl, hz'.symm⟩
    · exact mem0 T rfl hsaved hinS hinO hm
    · lia
  ·
    have hnz : (ow.getD 0 0#64 == 0#64) = false := by assumption
    have hpos : 0 < a.a.gs.length := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      have h2 : (ow.getD 0 0#64).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    xcut (.loop ⟨0, a.fe, a.x, a.φ, a.rt⟩)
    · exact ⟨regs0 T hsp hsaved hdf hkept hal hargs hacc hnR rfl rfl rfl rfl rfl rfl, hpos, by
        show (ow.getD 0 0#64).toNat = _; rw [hnG]; rfl⟩
    · exact mem0 T rfl hsaved hinS hinO hm
    · lia

theorem r_done {k : Nat} (hk : XInfixAt code k) (nd : Nat) (shw ow : List (BitVec 64))
    (a : IArgs T CrbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd shw ow a R ra t).Region ((crbIC T nd).Outcome 0 a R ra t) (.done g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, hile, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone, hrep,
    hgeo, hka, hφ, hpk, hrt, hroom⟩, hieq⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  delta FrameM FrameB
  xrun hk
  xend
  have hd' : Done a.a.p a.a.gs a.fe a.a.gs.length g.fe := hieq ▸ hdone
  have hcnt : (consBlockRecsBareTemp a.a.p 0 a.a.gs a.fe []).2.length = a.a.gs.length := by
    simp [crb_snd_length]
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () (Nat.repeat T.I.bumpGen a.a.gs.length a.σ) g.x g.φ g.rt ?_ hdf
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, trivial, ?_, hgeo, hka, ?_, hφ, by rw [← hieq]; exact hpk, hrt, hroom⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [hcnt] <;> rfl
  · show KRep T.V (consBlockRecsBareTemp a.a.p 0 a.a.gs a.fe []).1 g.x
      (Nat.repeat T.I.bumpGen a.a.gs.length a.σ)
    rw [Done.last hd', ← hieq]; exact hrep
  · rw [bumpN_store]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
  · have h40' : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
    rw [htsp, frame5s (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [h40']; lia)]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
    xsep hm'

theorem r_step {k : Nat} (hk : XInfixAt code k) (nd : Nat) (shw ow : List (BitVec 64))
    (a : IArgs T CrbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd shw ow a R ra t).Region ((crbIC T nd).Outcome 0 a R ra t) (.step g) := by
  xenter hk
  obtain ⟨hregs, hipos, hrbp⟩ := hpre
  have hile : g.i ≤ a.a.gs.length := hregs.2.2.2.2.1
  have hdec : (s.regs.rbp.toBitVec - 1#64).toNat = a.a.gs.length - g.i := dec_toNat hrbp
  delta FrameM FrameB
  xrun hk
  case ht =>
    rename_i hnz
    have hne : s.regs.rbp.toBitVec - 1#64 ≠ 0#64 := beq_eq_false_iff_ne.1 hnz
    have hlt : g.i < a.a.gs.length := by
      have : (s.regs.rbp.toBitVec - 1#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    xcut (.loop g)
    · exact ⟨hregs, hlt, hdec⟩
    · delta FrameM FrameB; dsimp only; xsep hm
    · lia
  case h.hf =>
    rename_i hz
    have heq : g.i = a.a.gs.length := by
      have : (s.regs.rbp.toBitVec - 1#64).toNat = 0 := by rw [hz]; rfl
      lia
    xcut (.done g)
    · exact ⟨hregs, heq⟩
    · delta FrameM FrameB; dsimp only; xsep hm
    · lia

theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd na : Nat) (hna : na ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc")) (shw ow : List (BitVec 64))
    (a : IArgs T CrbA) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.p.recs a.a.gs shw ow) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T nd shw ow a R ra t).Region ((crbIC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hregs, hlt, hrbp⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, hile, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hdone, hrep,
    hgeo, hka, hφ, hpk, hrt, hroom⟩ := id hregs
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  delta FrameM FrameB
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, g.fe, g.x, Nat.repeat T.I.bumpGen g.i a.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨64⟩⟩ : IArgs T G2.AlA)

    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => rfl
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    obtain rfl := pure_ok' hM1
    delta IAt
    dsimp only
    refine wpS_pure_in4 (fun ⟨hax, hrt1'⟩ => ?_)
    have hax' : s1.regs.rax.toBitVec = g.rt := hax
    have hr8 : round8 64 = 64 := rfl
    rw [hr8] at hrt1' ⊢
    obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
    by_cases hin : g.i < a.a.p.recs.length
    · obtain ⟨e, rw, hinE, hlE, -, hmi, hrp, -, -, -, -⟩ := hRs g.i hin
      have hinE' : InRO a.a.R s.regs.r12.toBitVec e := by
        rw [hr12, Nat.min_eq_left (Nat.le_of_lt hin)]; exact hinE
      have hlE6 : e.length = 6 := hlE
      have hrdE : RdOK s.regs.r12.toBitVec 48 := by
        have := roAcc_rd hxa.1 hinE'; rwa [hlE6] at this
      have hr13p : 0 < s.regs.r13.toBitVec.toNat := by lia
      rw [← ro_eq hinE']
      xrun hk
      case ht =>
        rename_i hz
        exfalso
        have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz]; rfl
        lia
      xcut (.c3 ⟨g.i, g.fe, x1, φ1, rt1⟩)
      · refine ⟨regs_mv T hregs rfl hrbx hr12 hr13 hile rfl rfl rfl hkept hdone hrep1 hgeo1 hka1 hφ1
          hext1_pk
          (by lia) hroom1, hlt, hrbp, ?_, ?_, ?_⟩
        · show s1.regs.rax.toBitVec.toNat + 64 = rt1.toNat
          rw [hax', hrt1']
        · show a.rt.toNat ≤ s1.regs.rax.toBitVec.toNat
          rw [hax']; exact hrt
        · rw [pack_eq, toNat_lohi]
          have hs : a.a.p.recs[g.i]? = some a.a.p.recs[g.i] := List.getElem?_eq_getElem hin
          have hmi' : (lo32 e 1).toNat = a.a.p.recs[g.i].mI := hmi
          have hrp' : (hi32 e 1).toNat = a.a.p.recs[g.i].rP := hrp
          simp only [d3, BlockShape.majorIdxAt, BlockShape.rulePrefixAt, hs]
          rw [← hmi', ← hrp']
      · rw [ro_eq hinE'] at hm
        delta FrameC FrameB
        dsimp only
        rw [hax']
        xsep hm
      · lia
    · have hr130 : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr13]; simp; lia)
      xstep 3
      case ht =>
        xcut (.c3 ⟨g.i, g.fe, x1, φ1, rt1⟩)
        · refine ⟨regs_mv T hregs rfl hrbx hr12 hr13 hile rfl rfl rfl hkept hdone hrep1 hgeo1 hka1 hφ1
          hext1_pk
            (by lia) hroom1, hlt, hrbp, ?_, ?_, ?_⟩
          · show s1.regs.rax.toBitVec.toNat + 64 = rt1.toNat
            rw [hax', hrt1']
          · show a.rt.toNat ≤ s1.regs.rax.toBitVec.toNat
            rw [hax']; exact hrt
          · show (0#64).toNat = d3 a.a.p g.i
            have hn : a.a.p.recs[g.i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hin)
            simp only [d3, BlockShape.majorIdxAt, BlockShape.rulePrefixAt, hn]; rfl
        · delta FrameC FrameB
          dsimp only
          rw [hax']
          xsep hm
        · lia
      all_goals first
        | (exfalso; rename_i hnz; exact absurd hr130 (beq_eq_false_iff_ne.1 hnz))
        | skip

set_option maxHeartbeats 4000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code k) (nd nm np : Nat) (hnm : nm ≤ nd) (hnp : np ≤ nd)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) (shw ow : List (BitVec 64))
    (a : IArgs T CrbA) (hrin : RecsAt a.a.R a.a.sh a.a.o a.a.p.recs a.a.gs shw ow) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T nd shw ow a R ra t).Region ((crbIC T nd).Outcome 0 a R ra t) (.c3 g) := by
  xenter hk
  obtain ⟨hregs, hlt, hrbp, hrax, hrtle, hrdx⟩ := hpre
  obtain ⟨htsp, hrbx, hr12, hr13, hile, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hdone, hrep,
    hgeo, hka, hφ, hpk, hrt, hroom⟩ := id hregs
  obtain ⟨-, -, ⟨-, -, -, hnames, hlive, htop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hinS, hlS, hnR, hRs, hinO, hlO, hnG, hOe⟩ := hrin
  obtain ⟨e, rw, hinE, hlE, htyp, hlps, -, -, -, -⟩ := hOe g.i hlt
  obtain ⟨e', hinE2, hlE2, hname⟩ := hnames g.i hlt
  have hlE4 : e.length = 4 := hlE
  have hag : e.getD 0 0#64 = e'.getD 0 0#64 := by
    refine ro_agree0 hinE hinE2 (by lia) (by lia)
      (F := memRegion a.rt (s.regs.rax.toBitVec.toNat - a.rt.toNat) ∗ memRegion s.regs.rax.toBitVec 64 ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        a.a.b.cells ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb g.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
      (m := m) (Satisfies.mono ?_ hmem)
    delta FrameC FrameB
    xent
  have hinE' : InRO a.a.R s.regs.rbx.toBitVec e := hrbx ▸ hinE
  have hrdE : RdOK s.regs.rbx.toBitVec 32 := by
    have := roAcc_rd hxa.1 hinE'; rwa [hlE4] at this
  have hwD : WrOK s.regs.rax.toBitVec 64 := by
    refine hra.2.2.2.within ?_
    have := s.regs.rax.toBitVec.isLt; have := a.rt.isLt
    have := hroom.le2
    rw [BitVec.toNat_sub]; lia
  have hmr := mi_rp_lt hRs g.i
  have hgl := hlive a.a.gs[g.i] (List.getElem_mem hlt)
  rw [← bumpN_store T g.i a.σ] at hgl
  delta FrameC FrameB
  rw [← ro_eq hinE']
  refine wpS_desc_words8 ?_
  intro w0 w1 w2 w3 w4 w5 w6 w7
  have hws : [w0, w1, w2, w3, w4, w5, w6, w7].length = 8 := rfl
  xrun hk
  rw [ro_eq hinE']
  simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
  have hdesc : G2.DescAt a.a.b a.a.R []
      [6#64, putW (putW w1 0 .W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 .W32
        (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)), e.getD 1 0#64, s.regs.rdx.toBitVec, 0#64, 0#64, 0#64, 0#64]
      (recAt a.a.p g.i a.a.gs[g.i]) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, hmr.1, hmr.2, rfl, rfl, rfl, rfl⟩
    · refine (lo32_desc _ _ _ _ _).trans ?_
      rw [BitVec.ushiftRight_zero, hag]; exact hname
    · exact (hi32_desc _ _ _ _ _).trans htyp
    · exact Or.inr (Or.inl hlps)
    · exact hrdx
  refine ConLecheX86.F2.Prove.F11.G2.wpS_callIX T (F := ?F2) (by xtgt) hcm
    (⟨a.S, a.B, g.fe, g.x, Nat.repeat T.I.bumpGen g.i a.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨s.regs.rax.toBitVec, [6#64, putW (putW w1 0 .W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 .W32
        (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)), e.getD 1 0#64, s.regs.rdx.toBitVec, 0#64, 0#64, 0#64, 0#64],
        recAt a.a.p g.i a.a.gs[g.i], a.a.b, a.a.R, []⟩⟩ : IArgs T G2.CmA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only [G2.WRCells]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨rfl, rfl, hdesc, hgl.1, htop⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ⟨RdOK.of_wr hwD, hxa.2, hxa.1, trivial⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp
    obtain rfl := pure_ok' hM1
    delta IAt
    dsimp only
    refine wpS_pure_r4 (fun hrt1e => ?_)
    subst hrt1e
    xrun hk
    refine wpS_callIW T (F := ?F3) (by xtgt) hop
      (⟨a.S, a.B, g.fe, x1, Nat.repeat T.I.bumpGen g.i a.σ, φ1, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨s1.regs.rax.toBitVec, recAt a.a.p g.i a.a.gs[g.i]⟩⟩ : IArgs T G2.OvA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact ⟨rfl, hgl.2, ConLecheX86.Compose.Bridge.ovl_pushOK_of_desc hrep.1.wf hdesc hgl.1⟩
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1
    case hwarg => exact hxp
    case hacc => exact hka1
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      obtain rfl := pure_ok' hM2
      delta IAt
      dsimp only
      refine wpS_pure_r4 (fun hrt2e => ?_)
      subst hrt2e
      have hrbx' : s.regs.rbx.toBitVec + 32#64 = a.a.o + BitVec.ofNat 64 (8 + 32 * (g.i + 1)) := by
        rw [hrbx, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ofs_add]
        congr 2
      have hdn := Done.step hlt hdone
      have hrep2' : KRep T.V (g.fe.pushOvl (recAt a.a.p g.i a.a.gs[g.i])) x2
          (Nat.repeat T.I.bumpGen (g.i + 1) a.σ) := by rw [bumpN_succ]; exact hrep2
      xrun hk
      case ht =>
        rename_i hz
        have hz0 : s.regs.r13.toBitVec.toNat = 0 := by rw [hz]; rfl
        xcut (.step ⟨g.i + 1, g.fe.pushOvl (recAt a.a.p g.i a.a.gs[g.i]), x2, φ2, g.rt⟩)
        · refine ⟨regs_mv T hregs rfl hrbx' ?_ ?_ (by show g.i + 1 ≤ _; lia) rfl rfl rfl hkept hdn hrep2'
            (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hka2 (Nat.le_trans hφ2 hφ1)
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) (Nat.le_refl _) hroom2, Nat.succ_pos _, ?_⟩
          · show s.regs.r12.toBitVec = _
            rw [hr12, show min g.i a.a.p.recs.length = min (g.i + 1) a.a.p.recs.length by lia]
          · show s.regs.r13.toBitVec.toNat = a.a.p.recs.length - (g.i + 1)
            lia
          · show s.regs.rbp.toBitVec.toNat = a.a.gs.length - (g.i + 1) + 1
            lia
        · have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (words_region _ _ (by simp)))))))) hm
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hm2
          rw [show G2.WRCells [] = emp from rfl] at hm2
          delta FrameM FrameB
          dsimp only
          rw [← junk_join hrtle (by lia : s.regs.rax.toBitVec.toNat ≤ g.rt.toNat),
            show g.rt.toNat - s.regs.rax.toBitVec.toNat = 64 by lia]
          xsep hm2
        · lia
      rename_i hnz
      have hnz' : s.regs.r13.toBitVec.toNat ≠ 0 := fun h =>
        beq_eq_false_iff_ne.1 hnz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      have hin : g.i < a.a.p.recs.length := by lia
      xcut (.step ⟨g.i + 1, g.fe.pushOvl (recAt a.a.p g.i a.a.gs[g.i]), x2, φ2, g.rt⟩)
      · refine ⟨regs_mv T hregs rfl hrbx' ?_ ?_ (by show g.i + 1 ≤ _; lia) rfl rfl rfl hkept hdn hrep2'
          (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hka2 (Nat.le_trans hφ2 hφ1)
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) (Nat.le_refl _) hroom2, Nat.succ_pos _, ?_⟩
        · show s.regs.r12.toBitVec + 48#64 =
            shw.getD 8 0#64 + BitVec.ofNat 64 (48 * min (g.i + 1) a.a.p.recs.length)
          rw [hr12, Nat.min_eq_left (Nat.le_of_lt hin), Nat.min_eq_left hin,
            show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ofs_add]
          (congr 2) <;> lia
        · show (s.regs.r13.toBitVec - 1#64).toNat = a.a.p.recs.length - (g.i + 1)
          exact dec_toNat (by lia)
        · show s.regs.rbp.toBitVec.toNat = a.a.gs.length - (g.i + 1) + 1
          lia
      · have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (words_region _ _ (by simp)))))))) hm
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hm2
        rw [show G2.WRCells [] = emp from rfl] at hm2
        delta FrameM FrameB
        dsimp only
        rw [← junk_join hrtle (by lia : s.regs.rax.toBitVec.toNat ≤ g.rt.toNat),
          show g.rt.toNat - s.regs.rax.toBitVec.toNat = 64 by lia]
        xsep hm2
      · lia

/-- **`ib_cons_recs_bare` meets its contract** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_alloc`, `ib_crec_make` and `ovl_push` meets their contracts. -/
theorem crb_meets_code {k : Nat} (hk : XInfixAt code k) (nd na nm np : Nat) (hle : na ≤ nd ∧ nm ≤ nd ∧ np ≤ nd)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (crbIC T nd).Meets 0 (Kraken.Labels.label! "ib_cons_recs_bare") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  obtain ⟨shw, ow, hrin⟩ := hargs.2.2.1.2.2.1
  exact (cuts T nd shw ow x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd (by lia) shw ow x hrin R ra t
      | .loop g => r_loop T hk nd na hle.1 hal shw ow x hrin R ra t g
      | .c3 g => r_c3 T hk nd nm np hle.2.1 hle.2.2 CR hcm hop shw ow x hrin R ra t g
      | .step g => r_step T hk nd shw ow x R ra t g
      | .done g => r_done T hk nd shw ow x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
