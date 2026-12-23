import ConLecheX86.F2.FlushCone.Cap16.PartZavEnv
import ConLecheX86.F2.Flush.Rehash.Inv2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Cap16 (cutTo)

namespace ConLecheX86.F2.Prove.Cap16.EnvLegBFlags

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM TiledW capViewCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)

open ConLecheX86.F2.Prove.F7 (NameFlagsOK NameFlagsX)
open ConLecheX86.Prove.F7 (WkNames NFlagW nflagW_zero natBinOpOfH?_none ne_wk_of_none)

/-! ## The transport, over plain stores and unit lists -/

/-- A name node is at least six units long (`Node.units = 2 * Node.words` for a node that is not 12 bytes, and a
name is at least three words), so its units `q + 4`, `q + 5` lie inside it. -/
theorem six_le_units_n (v : NodeN) : 6 ≤ (Node.n v).units := by
  cases v <;> simp [Node.units, Node.small, Node.words]

theorem flags_of_post {st stc st2 : Store} {us0 us1 us2 : List (BitVec 32)} {P : Nat} {fe : EnvV}
    (hwf : st.WF2) (hT : st.TiledS2 P) (hstc : stc = cutTo st P)
    (hf : NameFlagsOK st fe.wk us0) (hfx : NameFlagsX st fe us0)
    (hwk : WkNames st fe.wk) (hwklt : ∀ k : WkN, fe.wk.get k < P)
    (hdecl : ∀ (q : Handle) (nm : NodeN), stc.node? q = some (.n nm) →
        u64At us1 (q + 4) = u64At us0 (q + 4))
    (hnode : ∀ q, q < P → st2.node? q = st.node? q)
    (hwf2 : st2.WF2)
    (h3 : ∀ j, j < P → us2.getD j 0 = us1.getD j 0)
    (h4 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 us2 P) :
    NameFlagsOK st2 fe.wk us2 ∧ NameFlagsX st2 fe us2 := by
  have hcn : ∀ q : Handle, stc.node? q = if (q : Nat) < P then st.node? q else none := by
    intro q; rw [hstc, ConLecheX86.Prove.Cap16.cutTo_node?]
  have hwkc : WkNames stc fe.wk := by
    intro k
    obtain ⟨v, hv⟩ := hwk k
    exact ⟨v, by rw [hcn, if_pos (hwklt k)]; exact hv⟩
  have hlow : ∀ (q : Handle) (v : NodeN), st2.node? q = some (.n v) → (q : Nat) < P →
      u64At us2 (q + 4) = u64At us0 (q + 4) := by
    intro q v hq hlt
    have hs : st.node? q = some (.n v) := by rw [← hnode q hlt]; exact hq
    obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Env.entry_of_node? hs
    have h6 : 6 ≤ ent.node.units := by rw [hev]; exact six_le_units_n v
    have hspan : (q : Nat) + ent.node.units ≤ P :=
      ConLecheX86.Model.Store.TiledS2.no_straddle hwf hT q ent hent hlt
    have hu : u64At us2 (q + 4) = u64At us1 (q + 4) :=
      ConLecheX86.Prove.Store.u64At_congr (fun m hm => h3 m (by simp only [Handle] at *; omega))
    rw [hu, hdecl q v (by rw [hcn, if_pos hlt]; exact hs)]
  have hhigh : ∀ (q : Handle) (v : NodeN), st2.node? q = some (.n v) → ¬ ((q : Nat) < P) →
      u64At us2 (q + 4) = 0#64 ∧ stc.node? q = none := by
    intro q v hq hge
    obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Env.entry_of_node? hq
    have h6 : 6 ≤ ent.node.units := by rw [hev]; exact six_le_units_n v
    have hsp : (q : Nat) + ent.node.units ≤ st2.top := (hwf2.span q ent hent).2
    have hlt2 : (q : Nat) < st2.top := Nat.lt_of_lt_of_le (by omega) hsp
    exact ⟨(h4 q (Nat.le_of_not_lt hge) hlt2).1 (Or.inr (Or.inr ⟨v, hq⟩)), by rw [hcn, if_neg hge]⟩
  refine ⟨?_, ?_⟩
  · intro q v hq
    by_cases hlt : (q : Nat) < P
    · rw [hlow q v hq hlt]; exact hf q v (by rw [← hnode q hlt]; exact hq)
    · obtain ⟨hz, hn⟩ := hhigh q v hq hlt
      rw [hz]; exact nflagW_zero hwkc hn
  · intro c v hq op
    by_cases hlt : (c : Nat) < P
    · have e : u64At us2 (c + 4) = u64At us0 (c + 4) := hlow c v hq hlt
      rw [e]; exact hfx c v (by rw [← hnode c hlt]; exact hq) op
    · obtain ⟨hz, hn⟩ := hhigh c v hq hlt
      rw [hz, natBinOpOfH?_none (ne_wk_of_none hwkc hn)]
      have h0 : ((0#64 : BitVec 64) >>> 32).toNat = 0 := by
        rw [BitVec.toNat_ushiftRight]; rfl
      constructor
      · intro hc; simp at hc
      · intro hc; exfalso; omega

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

theorem flags_at_promoted (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hst : ∀ s : St L2, W.store s = s.rs.store)
    (hpt : ∀ S B (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), RV.pt S B s g = g.o.2.promoTop.toNat)
    (hRV : ∀ S B (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), RV.img S B s g = g.w.img)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (h : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    NameFlagsOK s'.core.store (fvW s').wk w.img2.us ∧
      NameFlagsX s'.core.store (fvW s') w.img2.us := by
  obtain ⟨-, hafter, hTiled0, hInv, hM2, hPost, -⟩ := h
  have hTiled : TiledW (capViewCM F11 Front M Lw) w.s w.g := hTiled0
  have hs' := congrArg Prod.fst hafter
  simp only at hs'
  subst hs'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnode, -, -, -, -, himgok, h3, -,
    h4, -⟩ := hPost
  refine flags_of_post (st := W.store w.s) (stc := cutTo (W.store w.s) (RV.pt S B w.s w.g))
    (us0 := (RV.img S B w.s w.g).us) (us1 := w.img'.us) (P := RV.pt S B w.s w.g)
    ?_ ?_ rfl ?_ ?_ ?_ ?_ hM2.2.1.decl hnode himgok.wf2 h3 h4
  · rw [hst w.s]; exact hInv.1.1.wf2
  · rw [hst w.s, hpt S B w.s w.g]; exact hTiled.tiled
  · rw [hRV S B w.s w.g, hst w.s]; exact hInv.1.2.2.1.flags
  · rw [hRV S B w.s w.g, hst w.s]; exact hInv.1.2.2.1.flagsX.of_wk rfl
  · rw [hst w.s]; exact hInv.1.2.2.1.wkN
  · intro k; rw [hpt S B w.s w.g]; exact hTiled.wkinl.1 k

end

end ConLecheX86.F2.Prove.Cap16.EnvLegBFlags
