import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F11.Blk.InstallView

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.Block
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-- A declaration number of the table's view names one of its constants. -/
theorem declLt {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}
    (hR : EnvRep st (EnvV.ofT E wk) img e) : ∀ h k, st.declOf h = k + 1 → k < E.consts.size := by
  intro h k hd
  obtain ⟨v, hv⟩ := hR.decl_name h (by omega)
  exact (litInv_entry hR).lt h v k hv hd

/-- A name node decodes (under `WF`). -/
theorem decodeN_of_name {st : Store} (hwf : st.WF2) {h : Handle} (hn : IsNameN st h) :
    (st.decodeN h).isSome = true := by
  obtain ⟨v, hv⟩ := hn
  exact ConLecheX86.Link.decodeN_isSome_of_view hwf.toWF (ConLecheX86.Link.viewN_of_node hv)

/-- A constant decodes (`decCI`) from the view's clauses for it and its rules' right-hand sides. -/
theorem decCI_isSome {st : Store} (hwf : st.WF2) {c : CInfoH} (hd : ConstDecs st c)
    (ht : (st.decodeE c.cv.type).isSome = true) (hN : CNames st c) (hL : ConstLive st c)
    (hR : ConLecheX86.Prove.F11.Blk.RhsLive st c) : (st.decCI c).isSome = true := by
  have hcv : (st.decCV c.cv).isSome = true := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.1
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp ((ConLecheX86.Prove.F11.Blk.IPfx.mapM_isSome_iff st.decodeN c.cv.lps).2 hd.2.1)
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
    simp [ConLecheX86.Model.Store.decCV, ConLecheX86.Model.Store.decNs, hn, hls, hT]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcv
  cases c with
  | axiomInfo cvF2 =>
    simp only [CInfoH.cv] at hv
    simp [ConLecheX86.Model.Store.decCI, hv]
  | defnInfo cvF2 x hint =>
    simp only [CInfoH.cv] at hv
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hd.2.2.1 cvF2 x hint rfl)
    simp [ConLecheX86.Model.Store.decCI, hv, he]
  | thmInfo cvF2 =>
    simp only [CInfoH.cv] at hv
    simp [ConLecheX86.Model.Store.decCI, hv]
  | indInfo cvF2 capsF2 =>
    simp only [CInfoH.cv] at hv
    obtain ⟨hc, ha⟩ := hN
    obtain ⟨l1, h1⟩ := Option.isSome_iff_exists.mp
      ((ConLecheX86.Prove.F11.Blk.IPfx.mapM_isSome_iff st.decodeN capsF2.all).2 fun n hn => decodeN_of_name hwf (ha n hn))
    obtain ⟨l2, h2⟩ := Option.isSome_iff_exists.mp
      ((ConLecheX86.Prove.F11.Blk.IPfx.mapM_isSome_iff st.decodeN capsF2.ctors).2 fun n hn => decodeN_of_name hwf (hc n hn))
    simp [ConLecheX86.Model.Store.decCI, ConLecheX86.Model.Store.decCaps, ConLecheX86.Model.Store.decNs, hv, h1,
      h2]
  | ctorInfo cvF2 nP nF T =>
    simp only [CInfoH.cv] at hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (decodeN_of_name hwf hN)
    simp [ConLecheX86.Model.Store.decCI, hv, hn]
  | recInfo cvF2 mI rP isK rulesF2 =>
    simp only [CInfoH.cv] at hv
    have hr : ∀ rl ∈ rulesF2, (st.decRule rl).isSome = true := by
      intro rl hrl
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (decodeN_of_name hwf (hN rl hrl))
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Prove.F11.Blk.IPfx.decFire_isSome (hL.2.2 rl hrl))
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hR cvF2 mI rP isK rulesF2 rfl rl hrl)
      simp [ConLecheX86.Model.Store.decRule, hn, hf, he]
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp ((ConLecheX86.Prove.F11.Blk.IPfx.mapM_isSome_iff st.decRule rulesF2).2 hr)
    simp [ConLecheX86.Model.Store.decCI, hv, hrs]

/-- The block's tables decode: `TableIn` (in `DLAt`) names each by its IND's name and level parameters. -/
theorem tabs_decPT {st : Store} (hwf : st.WF2) {b : Blk} {R : RO} {W : ConLecheX86.Prove.F11.G2.WR}
    {cs : List CInfoH} {tbs : List (Option ProjTableH)} {fvs : List RecRuleFireH}
    {dws : List (BitVec 64)}
    (hDL : ConLecheX86.Prove.F11.Blk.DLAt b R W cs tbs fvs dws)
    (hq : ∀ tb ∈ tbs.filterMap id, TabLive st tb) (hcs : ∀ c ∈ cs, ConstDecs st c) :
    ∀ t ∈ tbs.filterMap id, (st.decPT t).isSome = true := by
  intro t ht
  have hq' := hq t ht
  obtain ⟨o, ho, hot⟩ := List.mem_filterMap.mp ht
  simp only [id] at hot
  subst hot
  obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ho
  have hjc : j < cs.length := by rw [← hDL.2.2.1]; exact hj
  have hD := (hDL.2.2.2.1 j hjc hj).2
  rw [hjt] at hD
  have hc := hcs cs[j] (List.getElem_mem hjc)
  revert hD hc
  generalize cs[j] = c
  intro hD hc
  cases c with
  | indInfo cvF2 capsF2 =>
    obtain ⟨-, tw, -, -, -, -, -, -, -, hsn, hlp⟩ := hD
    refine ConLecheX86.Prove.F11.Blk.IPfx.decPT_isSome ?_ ?_ (decodeN_of_name hwf hq'.1) hq'.2
    · rw [hsn]; exact hc.1
    · rw [hlp]; exact hc.2.1
  | _ => exact (hD : False).elim

/-- **DECODES, WELL-KNOWN NAMES, THE TABLE DECODES after the install**, from the call's view and the block's
`RhsLive` / tables. -/
theorem env3_after {st : Store} (hwf : st.WF2) {E : EnvT} {wk : Wk} {cs : List CInfoH} {Q : List ProjTableH}
    {img : StoreImg2} {e : EnvImg} (hfr : Fresh st cs) (hlt : ∀ h k, st.declOf h = k + 1 → k < E.consts.size)
    (hx : st.Ext (instAll wk cs (st, E)).1) (h0 : EnvOKW (EnvV.pushAll cs (EnvV.ofT E wk)) st img e)
    (hrhs : ∀ c ∈ cs, ConLecheX86.Prove.F11.Blk.RhsLive st c) (hQ : ∀ t ∈ Q, (st.decPT t).isSome = true) :
    FoundDecs (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) ∧
      WkNames (instAll wk cs (st, E)).1 wk ∧
      EnvDec (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) := by
  have hfv := ConLecheX86.Prove.F11.Blk.IPfx.findV_after (wk := wk) Q hfr hlt
  have hb : (EnvV.pushAll cs (EnvV.ofT E wk)).base = (EnvV.ofT E wk).base := (ConLecheX86.Prove.F11.Blk.IPfx.pushAll_fields cs _).1
  have hw : (EnvV.pushAll cs (EnvV.ofT E wk)).wk = (EnvV.ofT E wk).wk := (ConLecheX86.Prove.F11.Blk.IPfx.pushAll_fields cs _).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro n c h
    rw [hfv] at h
    exact ConstDecs.ext hx (h0.decs n c h)
  · have hk := h0.wkN
    rw [hw] at hk
    exact hk.ext hx
  · apply ConLecheX86.Prove.F11.Blk.IPfx.envDec_after hx
    · have hd := h0.envDec
      unfold EnvDec at hd
      rw [hb] at hd
      exact hd
    · intro c hc
      have hfc := ConLecheX86.Prove.F11.Blk.IPfx.findV_pushAll_mem (E := E) (wk := wk) hfr hc
      exact decCI_isSome hwf (h0.decs _ _ hfc) (h0.types _ _ hfc) (h0.names _ _ hfc) (h0.lives _ _ hfc) (hrhs c hc)
    · exact hQ

end ConLecheX86.F2.Prove.F11.Blk.IPfx
