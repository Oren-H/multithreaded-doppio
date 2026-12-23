import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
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

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

/-- A load of width `w` at byte `o` of word `j` of a word list, `o + w.bytes ≤ 8`. -/
theorem rd_word_at' [XHost] {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (j o : Nat) (w : Width) (hj : j < ws.length) (hin : o + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at h
  have := MemRd.of_pts64_at (off := o) h hin
  rwa [wordOfBytes_bytesW64 _ _ _ hin] at this

/-- A load's fact in the context of a WP judgement. -/
theorem wpS_rdw [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (j o : Nat) (w : Width)
    (hj : j < ws.length) (hin : o + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((ws.getD j 0#64 >>> (8 * o)).setWidth w.bits) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_word_at' hq j o w hj hin haddr)

/-- Two forms of one address. -/
theorem addr3 (b : BitVec 64) {x c y d : Nat} (h : x + c = y + d) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 y + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, h]

/-- A sub-span of a readable word array, at word `j`, byte `o`. -/
theorem rd_at [XHost] {b : BitVec 64} {N : Nat} (h : RdOK b N) {j o len : Nat} (hj : 8 * j + o + len ≤ N) :
    RdOK (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) len := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact h.sub _ _ hj

/-- A part of a part. -/
theorem via_k {P K X F : SepProp} (h1 : P ⊢ K ∗ F) (h2 : K ⊢ X ∗ anyHeap) : P ⊢ X ∗ (anyHeap ∗ F) :=
  entails_trans h1 (entails_trans (sepConj_mono_left h2) (by rw [sepConj_assoc]; exact entails_refl _))

/-- A zero-extended u32 read of a word's low half is the word's field `0, 32`. -/
theorem zx_lo32' (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat =
    ConLecheX86.Prove.Store.fld w 0 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]; omega

/-- A zero-extended u32 read of a word's high half is the word's field `32, 32`. -/
theorem zx_hi32' (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat =
    ConLecheX86.Prove.Store.fld w 32 32 := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem fld32_lt (w : BitVec 64) (o : Nat) : ConLecheX86.Prove.Store.fld w o 32 < 2 ^ 32 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

/-- **Where `env_find` leaves a found constant**, the two areas as one (`Area`). -/
theorem crecAt_area {e : EnvImg} {c : CInfoH} {cj cb : BitVec 64} (h : CRecAt e c cj cb) :
    ∃ ws lim o, Area e cb ws lim ∧ cj = cb + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c := by
  obtain ⟨o, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · subst h2; exact ⟨_, _, o, Or.inl ⟨rfl, rfl, rfl⟩, h1, h3⟩
  · subst h2; exact ⟨_, _, o, Or.inr ⟨rfl, rfl, rfl⟩, h1, h3⟩

/-- An area of the image: its words in the knot's cells, readable, ending at or below `2 ^ 64`, its limit
inside. -/
theorem area_facts [XHost] (T : TierI) (L : EnvLink T.V) {x : KImg T.V} {S B : BitVec 64} {fe : EnvV} {st : Store}
    {im : StoreImg2} (hok : T.V.envOK fe st im x.env) (hacc : T.V.envAcc S B x.env) {cb : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (h : Area (L.img x.env) cb ws lim) :
    lim ≤ ws.length ∧ cb.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK cb (8 * ws.length) ∧
      (KCells T.V S B x ⊢ (cb ↦₆₄* ws) ∗ anyHeap) := by
  have hrep := L.ok _ _ _ _ hok
  have ha := L.acc _ _ _ hacc
  have hK : KCells T.V S B x ⊢ EnvCells S (L.img x.env) ∗ ?G := by
    unfold ConLecheX86.F2.Prove.F7.KCells; rw [L.cells]; xent
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1 h2 h3
    refine ⟨hrep.et_le, hrep.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    have hE : EnvCells S (L.img x.env) ⊢ ((L.img x.env).eb ↦₆₄* (L.img x.env).ews) ∗ ?Fa := by
      unfold EnvCells; xent
    refine entails_trans hK (entails_trans (sepConj_mono_left hE) ?_)
    rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
  · subst h1 h2 h3
    refine ⟨hrep.rt_le, Nat.le_of_lt hrep.rb_geom.2, RdOK.of_wr ha.2.2.2, ?_⟩
    have hE : EnvCells S (L.img x.env) ⊢ ((L.img x.env).rb ↦₆₄* (L.img x.env).rws) ∗ ?Fb := by
      unfold EnvCells; xent
    refine entails_trans hK (entails_trans (sepConj_mono_left hE) ?_)
    rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

/-- A counted list of an area is a list of the image (`Leaf.EnvListAt`). -/
theorem area_list {e : EnvImg} {cb : BitVec 64} {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle}
    (h : Area e cb ws lim) (hl : ListAt ws lim p ks) : Leaf.EnvListAt e (cb + BitVec.ofNat 64 (8 * p)) ks := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1 h2 h3; exact ⟨p, Or.inl ⟨rfl, hl⟩⟩
  · subst h1 h2 h3; exact ⟨p, Or.inr ⟨rfl, hl⟩⟩

theorem area_u32 {e : EnvImg} {cb : BitVec 64} {ws : List (BitVec 64)} {lim f : Nat} {hs : List Handle}
    (h : Area e cb ws lim) (hb : f + 1 + (hs.length + 1) / 2 ≤ lim)
    (hv : ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At ws (f + 1) i = hs[i]) :
    EnvU32At e (cb + BitVec.ofNat 64 (8 * (f + 1))) hs := by
  have hq : ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At ws 0 (2 * (f + 1) + i) = hs[i] := by
    intro i hi
    rw [← hv i hi]
    unfold ConLecheX86.Prove.Env.u32At
    rw [show 0 + (2 * (f + 1) + i) / 2 = f + 1 + i / 2 by omega, show (2 * (f + 1) + i) % 2 = i % 2 by omega]
  have hA : cb + BitVec.ofNat 64 (8 * (f + 1)) = cb + BitVec.ofNat 64 (4 * (2 * (f + 1))) := by
    rw [show 4 * (2 * (f + 1)) = 8 * (f + 1) by omega]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1 h2 h3; exact ⟨2 * (f + 1), Or.inl ⟨hA, by omega, hq⟩⟩
  · subst h1 h2 h3; exact ⟨2 * (f + 1), Or.inr ⟨hA, by omega, hq⟩⟩

theorem rec_facts {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH} {i : Nat} {rl : RecRuleH}
    (h : RuleSlot e r rb ci i rl rla) :
    ∃ ws lim o j, Area e rb ws lim ∧ r = rb + BitVec.ofNat 64 (8 * o) ∧ o + 6 ≤ lim ∧
      ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0) 0 32 = IR.mI ci ∧
      ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0) 32 32 = IR.rP ci ∧
      rla = rb + BitVec.ofNat 64 (8 * j) ∧ ConLecheX86.Prove.Env.RuleAt ws lim j rl := by
  obtain ⟨ws, lim, o, hA, hr, hok, ⟨cv, mI, rP, k, rulesF2, hci⟩, hrl, hrla⟩ := h
  subst hci
  obtain ⟨ho6, -, -, -, -, -, hmI, hrP, -, hrules⟩ := hok
  have hi : i < rulesF2.length := by
    simp only [recRules] at hrl
    exact (List.getElem?_eq_some_iff.mp hrl).1
  have hget : rulesF2[i] = rl := by
    simp only [recRules] at hrl
    exact (List.getElem?_eq_some_iff.mp hrl).2
  refine ⟨ws, lim, o, _, hA, hr, ho6, hmI, hrP, hrla, ?_⟩
  rw [← hget]; exact hrules i hi

theorem ctor_facts {e : EnvImg} {cj cb : BitVec 64} {c : CInfoH} {cv : CValH} {np nf : Nat} {ind : Handle}
    (h : CRecAt e c cj cb) (hc : c = .ctorInfo cv np nf ind) :
    ∃ ws lim o, Area e cb ws lim ∧ cj = cb + BitVec.ofNat 64 (8 * o) ∧ o + 6 ≤ lim ∧
      ConLecheX86.Prove.Store.fld (ws.getD (o + 3) 0) 0 32 = np ∧
      ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32) c.cv.lps := by
  obtain ⟨ws, lim, o, hA, hcj, hok⟩ := crecAt_area h
  have hok' := hok
  subst hc
  obtain ⟨ho6, -, hl, -, -, -, hnp, -⟩ := hok'
  exact ⟨ws, lim, o, hA, hcj, ho6, hnp, hl⟩

end ConLecheX86.F2.Prove.F11.Iota.PA
