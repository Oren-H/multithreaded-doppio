import ConLecheX86.F2.Prove.F5c.LiftGap
import ConLecheX86.F2.Compose.LinkF8.Ct
import X86WP.Mech.Conseq
import ConLecheX86.Prove.View.RBits
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.LiftFacts
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (ctyRead)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape ctPutS_live
  levels_decode viewE_of_decodeE constTyAtFH_hit constValAtFH_hit BvarOK.res)

namespace ConLecheX86.F2.Prove.F5c.Lift.Cty
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

/-! ## The put writes only inside a node (K2: the knot post's `KPadsKept`) -/

/-- Every unit that no node of `st` covers is unchanged from `us` to `us'`. -/
def OffKeep (st : Store) (us us' : List (BitVec 32)) : Prop :=
  ∀ u : Nat, (∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ¬ (h ≤ u ∧ u < h + ent.node.units)) →
    us'.getD u 0 = us.getD u 0

theorem OffKeep.trans {st : Store} {us us1 us2 : List (BitVec 32)} (h1 : OffKeep st us us1)
    (h2 : OffKeep st us1 us2) : OffKeep st us us2 :=
  fun u hu => (h2 u hu).trans (h1 u hu)

/-- `kr_fresh`'s units change only where a node starts. -/
theorem OffKeep.of_fresh {st : Store} {us us' : List (BitVec 32)}
    (hw : ConLecheX86.F2.Prove.Kept.Fresh.FreshW st us us') : OffKeep st us us' := by
  intro u hu
  rcases hw.2 u with e | ⟨hn, -⟩
  · exact e
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.F5c.Lift.Facts.entry_of_node hv
    exact absurd ⟨Nat.le_refl u, Nat.lt_add_of_pos_right (Node.units_pos _)⟩ (hu u ent hent)

/-- The put's write (unit `k + 6 + o / 4` of the 8-unit node `k`) is covered by `k`. -/
theorem OffKeep.put3 {st : Store} {k : Nat} {ek : Entry} (hk : st.nodes[k]? = some ek) (hk8 : ek.node.units = 8)
    {o : Nat} (ho : o / 4 < 2) (us : List (BitVec 32)) (v : Nat) :
    OffKeep st us (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us k v) := by
  intro u hu
  have hne : u ≠ k + 6 + o / 4 := by
    intro e
    refine hu k ek hk ⟨?_, ?_⟩
    · ((try simp only [Handle] at *); omega)
    · rw [hk8]; ((try simp only [Handle] at *); omega)
  rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem post_offKeep {o : Nat} (ho : o / 4 < 2) {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {st' : Store}
    {img' : StoreImg2} {n us : Handle}
    (hk : x.fx.st.node? x.h = some (.e (.const n us)))
    (hp : ConLecheX86.F2.Prove.Kept.CtPut.Post o x st' img') : OffKeep x.fx.st x.fx.img.us img'.us := by
  obtain ⟨ek, hek, hekn⟩ := ConLecheX86.Prove.F5c.Lift.Facts.entry_of_node hk
  have hk8 : ek.node.units = 8 := by rw [hekn]; rfl
  unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hp
  split at hp
  · obtain ⟨img1, -, -, hfw, himg⟩ := hp
    have h1 : OffKeep x.fx.st x.fx.img.us img1.us := OffKeep.of_fresh hfw.2
    split at himg
    · subst himg; exact h1
    · subst himg; exact h1.trans (OffKeep.put3 hek hk8 ho _ x.v)
  · obtain ⟨rfl, rfl⟩ := hp
    exact OffKeep.put3 hek hk8 ho _ x.v

/-- The kept image after a call: the walk memo's generation and words replaced. -/
def keptW' (kp : ConLecheX86.F2.Prove.View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : ConLecheX86.F2.Prove.View.KeptW :=
  { kp with gen := gen', walk := ws' }

/-- The knot image after a call. -/
def ximg {L2 : Lim2} (L : WholeLaws L2) (x : KImg (wholeKView L)) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : KImg (wholeKView L) :=
  ⟨img', vi', x.env, keptW' x.kept gen' ws', x.hs⟩

end ConLecheX86.F2.Prove.F5c.Lift.Cty
