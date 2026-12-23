import ConLecheX86.Prove.F11.Nest.NestLemmas
import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.Prove.F11.G4T.CtorAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.EnvLps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

theorem lends_drop {O L J : SepProp} (h : Lends O (L ∗ J)) : Lends O L := by
  intro hh hO
  obtain ⟨h₁, h₂, hd, he, hp, hl, ⟨la, lb, _, hel, hLa, _⟩, hsub⟩ := h hh hO
  refine ⟨h₁, h₂, hd, he, hp, la, hLa, ⟨fun a c hc => hsub.cells a c ?_, ?_⟩⟩
  · rw [hel]; exact Lend.union_phys_left hc
  · funext a
    have e := congrFun hsub.mapped a
    rw [hel] at e
    simp only [Heap.union, Bool.or_eq_false_iff] at e
    exact e.1

theorem listAt_lpsAt {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle}
    (h : ConLecheX86.Prove.Env.ListAt ws lim p ks) : ConLecheX86.Prove.F1.Decl.LpsAt ws lim p ks := h

theorem ls_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    {vs : List Handle} (hv : st.viewLs? h = some vs) :
    h + 4 ≤ img.us.length ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 vs.length ∧ vs.length < 2 ^ 32 := by
  unfold Store.viewLs? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    have hnode : ent.node = .ls vs := by
      revert hv; cases ent.node <;> simp
    have h2 := (hok.wf2.span h ent hn).2
    have hu : ent.node.units = 2 * (2 + (vs.length + 1) / 2) := by rw [hnode]; rfl
    rw [hu] at h2
    have h2' : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd h (2 * (2 + (vs.length + 1) / 2))) st.top := h2
    have hf := (hok.arena.node h ent hn).2
    rw [hnode] at hf
    have hfit := hok.wf2.fits h ent hn
    rw [hnode] at hfit
    simp only [Node.fits, decide_eq_true_eq] at hfit
    have := hok.wf2.top_le
    have hlen := hok.arena.len
    refine ⟨by omega, ?_, hfit⟩
    have hlo := ConLecheX86.Prove.Store.WordsU.u64At_lo img.us (h + 2)
    rw [hf.1] at hlo
    rw [← hlo]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]

def KRest2 (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem kcells_eq2 (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest2 V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest2, sepConj_assoc]

theorem kcells_env2 [XHost] (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : KImg V) {b : BitVec 64} {ws : List (BitVec 64)}
    {G : SepProp} (h : V.envCells S B x.env = (b ↦₆₄* ws) ∗ G) :
    ∃ Rest, KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ ((b ↦₆₄* ws) ∗ Rest) := by
  refine ⟨(((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
    V.T.cells S x.tv ∗ G ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept, ?_⟩
  rw [kcells_eq2]
  unfold KRest2
  rw [h]
  exact SepProp.Entails.antisymm (by xent) (by xent)

theorem ct_env_list2 [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64}
    {e : ConLecheX86.Prove.Env.EnvImg} {A : BitVec 64} {ks : List Handle}
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hacc : ConLecheX86.Prove.Env.EnvAcc e)
    (h : ConLecheX86.Prove.F11.Nest.LpsEnv e A ks) :
    ∃ (b : BitVec 64) (ws : List (BitVec 64)) (lim p : Nat) (G : SepProp),
      A = b + BitVec.ofNat 64 (8 * p) ∧ ConLecheX86.Prove.Env.ListAt ws lim p ks ∧ lim ≤ ws.length ∧
      b.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK b (8 * ws.length) ∧
      ConLecheX86.Prove.Env.EnvCells S e = (b ↦₆₄* ws) ∗ G := by
  obtain ⟨p, ⟨hA, hL⟩ | ⟨hA, hL⟩⟩ := h
  · obtain ⟨G, hG⟩ := ConLecheX86.Prove.F11.G4T.CtorAt.ct_envCells_eb S e
    exact ⟨e.eb, e.ews, e.et, p, G, hA, hL, hrep.et_le, hrep.eb_geom.2, RdOK.of_wr hacc.1, hG⟩
  · obtain ⟨G, hG⟩ := ConLecheX86.Prove.F11.G4T.CtorAt.ct_envCells_rb S e
    exact ⟨e.rb, e.rws, e.rt, p, G, hA, hL, hrep.rt_le, (Nat.le_of_lt hrep.rb_geom.2), RdOK.of_wr hacc.2.2.2, hG⟩

end ConLecheX86.F2.Prove.F11.Nest.EnvLps

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.EnvLps
open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts (nlkLoc nlkXc)

variable [XHost]

theorem envWords_lpsRO {b A : BitVec 64} {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle}
    (hA : A = b + BitVec.ofNat 64 (8 * p)) (hL : ConLecheX86.Prove.Env.ListAt ws lim p ks)
    (hlim : lim ≤ ws.length) (hrd : RdOK b (8 * ws.length)) :
    (b ↦₆₄ᵣ* ws) ⊢ LpsRO A ks ∗ (b ↦₆₄ᵣ* ws) :=
  blk_lpsRO (b := ⟨b, ws, lim⟩) ⟨p, hA, listAt_lpsAt hL⟩ hrd hlim

variable (T : TierI)

end ConLecheX86.F2.Prove.F11.Nest
