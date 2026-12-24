import ConLecheX86.F2.Prove.F7.Infer.ClosedVals
import ConLecheX86.F2.Prove.F7.Infer.BindLeaf
import ConLecheX86.F2.Prove.F7.Infer.BindTMem
import ConLecheX86.F2.Prove.F7.Infer.Binders
import ConLecheX86.Hand.Prove.F7.DomMatch.GoSig
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.Infer.AppPlain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

/-- What the three regions take from `WCore`: the stack and the buffer in numbers, the entry's registers. -/
theorem wcore_facts {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {pi : Bool}
    {ty b : Handle} {σc : RState} {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc nm bt : Nat}
    {fvs ss : List Handle} {s : MachineData} (h : WCore W n y t pi ty b σc xc φc nm bt fvs ss s) :
    s.regs.r15.toBitVec = y.B ∧ s.regs.r14.toBitVec = y.S ∧ nm ≤ 16777217 ∧
      RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) ∧ s.regs.rsp.toBitVec.toNat + 48 < 2 ^ 64 ∧
      s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 ∧
      y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat ∧
      WrOK (s.regs.rbp.toBitVec - 48#64) (48 + 8 * nm) ∧ WrOK s.regs.rbp.toBitVec (4 * nm) ∧
      StackArea y.lo (s.regs.rsp.toBitVec - 8#64) ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      (∀ a ∈ fvs, a < 2 ^ 32) ∧ bt < 2 ^ 32 := by
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩,
    h13, hfl, hsl, hfvs, hfok, hss, hbt, hn1, hnF, hpi⟩ := h
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcO : cOf nm % 16 = 0 := by unfold cOf; omega
  have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hB' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  refine ⟨hB', by rw [h14]; exact hS, hnB, hB' ▸ (hacc.of_geom hG).1.2.1, by omega, hbpN, hlo1,
    harea.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega),
    harea.2.2.within (by simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo1; omega), ⟨?_, ?_, harea.2.2.within ?_⟩,
    by omega, fun a ha => (hfvs a ha).lt32 hrep.1.wf, hbt.lt32 hrep.1.wf⟩
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega

/-- `WCore` at another state of the machine that keeps the callee-saved registers, and another state of the store. -/
theorem wcore_next {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {pi : Bool}
    {ty b : Handle} {σc σ' : RState} {xc x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc φ' nm bt : Nat}
    {fvs ss : List Handle} {s : MachineData} (h : WCore W n y t pi ty b σc xc φc nm bt fvs ss s)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) xc x') (hext : σc.store.Ext σ'.store) (hφ' : φ' ≤ φc)
    (hpk : ConLecheX86.F2.Prove.F7.KPadsKept σc.store σ'.store xc.img x'.img) (hN : FvN σ' y.a.d fvs) {q : MachineData}
    (e1 : q.regs.rsp = s.regs.rsp) (e2 : q.regs.rbp = s.regs.rbp) (e3 : q.df = false) (e4 : Kept t q)
    (e5 : q.regs.r14 = s.regs.r14) (e6 : q.regs.r15 = s.regs.r15) (e7 : q.regs.r12 = s.regs.r12)
    (e8 : q.regs.r13 = s.regs.r13) : WCore W n y t pi ty b σ' x' φ' nm bt fvs ss q := by
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep0, hG, hX, hφ, hX_pk⟩,
    h13, hfl, hsl, hfvs, hfok, hss, hbt, hn1, hnF, hpi⟩ := h
  exact ⟨⟨by rw [e1]; exact hsz, by rw [e1, e2]; exact hbp, by rw [e1]; exact hlimr⟩,
    ⟨e3, e4, by rw [e5]; exact h14, by rw [e6]; exact h15, by rw [e7]; exact h12, hent, hf, hd32, hview, hacc⟩,
    ⟨hrep, hG.trans hgeo, hX.snoc hext, Nat.le_trans hφ' hφ,
      ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext) hX_pk hpk⟩,
    by rw [e8]; exact h13, hfl, hsl, fun v hv => (hfvs v hv).ext hext, hN,
    fun v hv => SOK.ext hext (hss v hv), hbt.ext hext, hn1, hnF, hpi⟩

/-- The closing is a step on the store alone. -/
theorem close_store {d : Nat} {vs : List Handle} {e r : Handle} {σ σ' : RState} (h : clF2 d vs e σ = .ok (r, σ')) :
    ∃ st, True ∧ σ' = { σ with store := st } := by
  unfold clF2 closeHF2 at h
  obtain ⟨st, -, rfl⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  exact ⟨st, trivial, rfl⟩

set_option maxHeartbeats 1600000 in
/-- `infer_body__lclose`: `abs_range(bt, d, nm, 0)`, on to `infer_body__lout` at `J = nm`. -/
theorem r_lclose {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nab : Nat} (hnab : nab + 512 ≤ cStackSlack)
    (hab : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm bt : Nat) (fvs ss : List Handle) (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.lclose σc xc φc nm bt fvs ss w24 w16) := by
  xenter hk
  obtain ⟨hC, hax, hM⟩ := hpre
  obtain ⟨hBs, hSs, hnB, hBw, hrspL, hbpN, hlo1, hw1, hw2, harea8, hal0, h32, hbt32⟩ := wcore_facts W hC
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩,
    h13, hfl, hsl, hfvs, hfok, hss, hbt, hn1, hnF, hpi0⟩ := id hC
  subst hpi0
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  simp only [BMem, KnotWords]
  rw [← hBs]
  xrun hk
  xcallKF2 hab with ({ y with x := xc, σ := σc, φ := φc, a := (⟨bt, y.a.d, fvs⟩ : CA) } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CA) (frame := F3)
  case hxi => trivial
  case hxf => exact hfok.nest
  case hmem =>
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hax hbt32, h12, h13.trans hfl.symm, hbt⟩
  case hrep => exact hrep
  case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed =>
    show y.lo.toNat + nab + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnab; omega
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    dsimp only at hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    obtain ⟨hr3, hl3⟩ := hres3
    replace hr3 : s3.regs.rax.toBitVec.toNat = v3 := hr3
    have hv3 : v3 < 2 ^ 32 := hl3.lt32 hrep3.1.wf
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xrun hk
    xcut (.lout σ3 x3 φ3 nm nm v3 fvs ss w24 w16)
    case pre =>
      refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12,
        ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩,
        ⟨hrep3, hG.trans hgeo3, hX.snoc hext3, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext3) hX_pk hext3_pk⟩,
        zx32 hr3 hv3, h13, ?_, hsl, hfl, fun v hv => SOK.ext hext3 (hss v hv),
        hl3, Nat.le_refl _, hn1, hnF, hfok.step (hcf.strict hrep) (close_store hm3) hext3⟩, rfl⟩
      rw [hM, List.take_of_length_le (by omega)]
      exact under_congr (closeW_run hm3)
    case mem =>
      simp only [BMem, KnotWords]
      rw [← hBs]
      xsep hm
    case meas => omega

/-- The cells of the variables as the range of `dom_match_go0`. -/
theorem match_cells (e t : Handle) (q r : BitVec 64) (cs : List (BitVec 32)) (hr : r.toNat = cs.length)
    (hc : 4 * cs.length < 2 ^ 64) :
    X86WP.Heap.pointsToWords32 q cs = DMA.xcells ⟨e, q + r * 4#64, cs, t⟩ :=
  range_cells e q r cs 0 hr hc

/-- The tag byte read at a node, compared with `7`. -/
theorem tag7 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (ws.getD h 0#32) = 7#8) : ∃ t b, e = .forallE t b := by
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := tag_word har hv
  have h7 := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h7
  cases e <;> simp only [tagOf] at htw <;> first | exact ⟨_, _, rfl⟩ | omega

theorem ntag7 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (ws.getD h 0#32) == 7#8) = false) : tagOf (.e e) ≠ 7 := by
  intro h7
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := tag_word har hv
  apply ne_of_beq_false ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The registers at `infer_body__bdone` from `WCore` and the answer. -/
theorem dpre_of_core {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {pi : Bool}
    {ty b : Handle} {σc : RState} {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc nm bt v : Nat} {fl : Bool}
    {fvs ss : List Handle} {q : MachineData} (h : WCore W n y t pi ty b σc xc φc nm bt fvs ss q)
    (hbx : q.regs.rbx.toBitVec.toNat = v + fl.toNat * 2 ^ 32)
    (hM : armM L K pi P n y.a y.fe y.e y.σ = .ok ((v, fl), putCtx σc y.σ.store.ctx)) (hl : LiveE σc.store v) :
    DPre L W K P n y t pi ty b σc xc φc nm v fl (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) q := by
  obtain ⟨h1, h2, h3, h13, hfl, hsl, -, -, -, -, hn1, hnF, -⟩ := h
  exact ⟨h1, h2, h3, hbx, hM, hl, by rw [List.length_map, hfl], by rw [List.length_map, hsl], hn1, hnF⟩

/-- A run of the match reads the store. -/
theorem match_run {e t : Handle} {top : BitVec 64} {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) {σ σ' : RState}
    {r : Bool}
    (h : domMatchCallH e (DMA.args ⟨e, top, vs.map (BitVec.ofNat 32), t⟩) t σ = .ok (r, σ')) :
    domMatchCall σ.store e vs.toArray t = r ∧ σ' = σ := by
  have e1 : DMA.args ⟨e, top, vs.map (BitVec.ofNat 32), t⟩ = vs.toArray := by
    simp only [DMA.args, map_toNat_ofNat32 h32]
  rw [e1] at h
  have h' : (Except.ok (domMatchCall σ.store e vs.toArray t, σ) : Except _ (Bool × RState)) = .ok (r, σ') := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1, h'.2.symm⟩

set_option maxHeartbeats 8000000 in
/-- `infer_body__lwl`: one arrow of the wanted type beside one binder; after the last binder the match of the arrow's
body with the body's type. -/
theorem r_want {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {ndm : Nat} (hndm : ndm + 512 ≤ cStackSlack)
    (hdm : (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ndm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm bt p j : Nat) (fvs ss : List Handle)
    (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.want σc xc φc nm bt p j fvs ss w24 w16) := by
  xenter hk
  obtain ⟨hC, hax, hdi, hdx, hcx, hjn, hpl, ⟨hPne, hPl, hpN⟩, hM, hbd⟩ := hpre
  obtain ⟨hBs, hSs, hnB, hBw, hrspL, hbpN, hlo1, hw1, hw2, harea8, hal0, h32, hbt32⟩ := wcore_facts W hC
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩,
    h13, hfl, hsl, hfvs, hfok, hss, hbt, hn1, hnF, hpi0⟩ := id hC
  subst hpi0
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  obtain ⟨-, hp3, -, -, hp32⟩ := blive_facts hrep.1 hpl
  have hp32' : (p : Nat) < 2 ^ 32 := hp32
  rw [← hdi] at hp3
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.1 hpl
  have hjs : j < ss.length := by omega
  have hsj : LiveE σc.store ss[j] := by
    have := hss _ (List.getElem_mem hjs)
    simpa only [SOK, Bool.false_eq_true, ↓reduceIte] using this
  have hsj32 : (ss[j] : Nat) < 2 ^ 32 := hsj.lt32 hrep.1.wf
  have hslen : (ss.map (BitVec.ofNat 32)).length = nm := by rw [List.length_map, hsl]
  have hsw : (ss.map (BitVec.ofNat 32)).getD j 0#32 = BitVec.ofNat 32 ss[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjs]; rfl
  have hdrop : ss.drop j = ss[j] :: ss.drop (j + 1) := List.drop_eq_getElem_cons hjs
  have hws : WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm)) (4 * nm) := hw1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hWN : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → Kept t q →
      q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
      WCore W n y t false ty b σc xc φc nm bt fvs ss q := fun q e1 e2 e3 e4 e5 e6 e7 e8 =>
    wcore_next W hC hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _)
      (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) hfok e1 e2 e3 e4 e5 e6 e7 e8
  rw [bmem_text W pw hbp]
  have ecx : s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 = s.regs.rcx.toBitVec := by
    rw [hcx]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [← hcx] at hws
  simp only [TMem]
  rw [← hBs, ecx]
  have eraxE : s.regs.rax.toBitVec = BitVec.ofNat 64 bt := ofNat_of_toNat hax
  xrun hk
  ·
    rename_i hnt
    rw [hdi] at hnt
    xcut (.lclose σc xc φc nm bt fvs ss w24 w16)
    case pre =>
      refine ⟨hWN _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hax, ?_⟩
      rw [hM, hdrop]
      exact under_congr (walk_node hvp (ntag7 hrep.1.arena hvp hnt))
    case mem =>
      rw [bmem_text W pw hbp]
      simp only [TMem]
      rw [← hBs, ecx]
      xsep hm
    case meas => omega
  ·
    rename_i htag hne
    have htag' := htag
    rw [hdi] at htag'
    obtain ⟨t', b', rfl⟩ := tag7 hrep.1.arena hvp htag'
    obtain ⟨htl, hbl, -, -⟩ := kids_mkB (pi := true) hrep.1.wf2 hvp
    obtain ⟨hut, hub⟩ := word1_mkB (pi := true) hrep.1.arena hvp
    have ht32 : (t' : Nat) < 2 ^ 32 := htl.lt32 hrep.1.wf
    have hb32 : (b' : Nat) < 2 ^ 32 := hbl.lt32 hrep.1.wf
    have hut' : xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 t' := by rw [hdi]; exact hut
    have hub' : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b' := by
      rw [hdi]; exact unit_val hub hb32
    rw [hdx, hsw, hut'] at hne
    xcut (.lclose σc xc φc nm bt fvs ss w24 w16)
    case pre =>
      refine ⟨hWN _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hax, ?_⟩
      rw [hM, hdrop]
      refine under_congr (walk_dom hvp ?_)
      intro he
      apply ne_of_beq_false hne
      rw [he]
    case mem =>
      rw [bmem_text W pw hbp]
      simp only [TMem]
      rw [← hBs, ecx]
      xsep hm
    case meas => omega
  ·
    rename_i htag heq hlt
    have htag' := htag
    rw [hdi] at htag'
    obtain ⟨t', b', rfl⟩ := tag7 hrep.1.arena hvp htag'
    obtain ⟨htl, hbl, -, -⟩ := kids_mkB (pi := true) hrep.1.wf2 hvp
    obtain ⟨hut, hub⟩ := word1_mkB (pi := true) hrep.1.arena hvp
    have ht32 : (t' : Nat) < 2 ^ 32 := htl.lt32 hrep.1.wf
    have hb32 : (b' : Nat) < 2 ^ 32 := hbl.lt32 hrep.1.wf
    have hut' : xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 t' := by rw [hdi]; exact hut
    have hub' : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b' := by
      rw [hdi]; exact unit_val hub hb32
    rw [hdx, hsw, hut'] at heq
    have het : ss[j] = t' := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hsj32, Nat.mod_eq_of_lt ht32] at this
    have hrdx : (s.regs.rdx.toBitVec + 1#64).toNat = j + 1 := by
      simp only [BitVec.toNat_add, hdx, BitVec.toNat_ofNat]; omega
    have hj1 : j + 1 < nm := by
      simp only [BitVec.ult, decide_eq_true_eq, hrdx, h13] at hlt; exact hlt
    xcut (.want σc xc φc nm bt b' (j + 1) fvs ss w24 w16)
    case pre =>
      refine ⟨hWN _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hax, hub', hrdx, hcx, hj1, hbl,
        ⟨hPne, hPl, hpN⟩, ?_, (App.pi_bounded hrep.1.wf hvp hbd).2⟩
      rw [hM, hdrop, het]
      exact under_congr (walk_step hvp)
    case mem =>
      rw [bmem_text W pw hbp]
      simp only [TMem]
      rw [← hBs, ecx]
      xsep hm
    case meas => omega
  ·
    rename_i htag heq hge
    have htag' := htag
    rw [hdi] at htag'
    obtain ⟨t', b', rfl⟩ := tag7 hrep.1.arena hvp htag'
    obtain ⟨htl, hbl, -, -⟩ := kids_mkB (pi := true) hrep.1.wf2 hvp
    obtain ⟨hut, hub⟩ := word1_mkB (pi := true) hrep.1.arena hvp
    have ht32 : (t' : Nat) < 2 ^ 32 := htl.lt32 hrep.1.wf
    have hb32 : (b' : Nat) < 2 ^ 32 := hbl.lt32 hrep.1.wf
    have hut' : xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 t' := by rw [hdi]; exact hut
    have hub' : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b' := by
      rw [hdi]; exact unit_val hub hb32
    rw [hdx, hsw, hut'] at heq
    have het : ss[j] = t' := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hsj32, Nat.mod_eq_of_lt ht32] at this
    have hrdx : (s.regs.rdx.toBitVec + 1#64).toNat = j + 1 := by
      simp only [BitVec.toNat_add, hdx, BitVec.toNat_ofNat]; omega
    have hj1 : j + 1 = nm := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hrdx, h13] at hge; omega
    have hM2 : armM L K false P n y.a y.fe y.e y.σ =
        under y.σ.store.ctx (lamWantHF2 (K y.fe n y.e) y.a.d P nm fvs.toArray ss.reverse bt b') σc := by
      rw [hM, hdrop, het]
      refine under_congr ?_
      rw [walk_step hvp, List.drop_of_length_le (by omega)]
      exact walk_done
    obtain ⟨-, hb3, -, -, -⟩ := blive_facts hrep.1 hbl
    rw [← hub'] at hb3
    have erdiE : BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 b' :=
      ofNat_of_toNat hub'
    have hlenm : (fvs.map (BitVec.ofNat 32)).length = nm := by rw [List.length_map, hfl]
    rw [match_cells b' bt s.regs.rbp.toBitVec s.regs.r13.toBitVec (fvs.map (BitVec.ofNat 32)) (by rw [hlenm, h13])
      (by rw [hlenm]; omega)]
    have hwf := hrep.1.wf
    have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
    have htrL := t.regs.rsp.toBitVec.isLt
    xrun hk
    ·
      xcut (.wbuild σc xc φc nm bt b' fvs ss)
      case pre =>
        exact ⟨hWN _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hbl, ⟨hPne, hPl, hpN⟩, hM2⟩
      case mem =>
        rw [bmem_text W pw hbp]
        simp only [TMem]
        rw [← hBs, ecx, ← eraxE, ← erdiE, match_cells b' bt s.regs.rbp.toBitVec s.regs.r13.toBitVec
          (fvs.map (BitVec.ofNat 32)) (by rw [hlenm, h13]) (by rw [hlenm]; omega)]
        xsep hm
      case meas => omega
    · xcallK (App.domMatchFitK_of hdm) with ({ y with
          x := xc, σ := σc, φ := φc,
          a := (⟨b', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, fvs.map (BitVec.ofNat 32), bt⟩ : DMA) } :
            KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) DMA) (frame := F1)
      case hmem =>
        simp only [KAt, bKCells_eq]
        rw [← hBs]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs =>
        refine ⟨⟨hub', zx32 hax hbt32, rfl, rfl, ?_, ?_, ?_, dec_of_live hwf hbl, dec_of_live hwf hbt,
          dec_of_live32 hwf hfvs h32⟩, fun v hv => ?_, fun E hE => ?_⟩
        · show s.regs.r13.toBitVec.toNat = _
          rw [hlenm, h13]
        · show 1 ≤ (fvs.map (BitVec.ofNat 32)).length
          rw [hlenm]; exact hn1
        · show 4 * (fvs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
          rw [hlenm]
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
          omega
        · have h0 : σc.store.lbr v.toNat = 0 := hfok.ok.closed hwf h32 v hv
          show lbrCut σc.store v.toNat 0 = true
          simp only [lbrCut, h0]; decide
        · show E.looseBVarsBounded (0 + (fvs.map (BitVec.ofNat 32)).length) = true
          rw [hlenm, Nat.zero_add, ← hj1]
          exact (App.pi_bounded hwf hvp hbd).2 E hE
      case hrep => exact hrep
      case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
      case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
      case hlo => exact hslack
      case hneed => show y.lo.toNat + ndm + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hndm; omega
      case hacc => exact hacc.of_geom hG
      case hxacc =>
        show RdOK _ (4 * (fvs.map (BitVec.ofNat 32)).length)
        refine RdOK.within_wr hw2 ?_
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s3 r3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        obtain ⟨hr3, rfl⟩ := match_run h32 hm3
        obtain ⟨hr1, hr1b⟩ := hres3
        have hr1' : s3.regs.rax.toBitVec.toNat ≤ 1 := hr1
        have hr1b' : s3.regs.rax.toBitVec.toNat = 1 → r3 = true := hr1b
        have hWN3 : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → Kept t q →
            q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 →
            q.regs.r13 = s.regs.r13 → WCore W n y t false ty b σ3 x3 φ3 nm bt fvs ss q :=
          fun q e1 e2 e3 e4 e5 e6 e7 e8 => wcore_next W hC hrep3 hgeo3 hext3 hφ3 hext3_pk hfok e1 e2 e3 e4 e5 e6 e7 e8
        simp only [KAt, bKCells_eq]
        rw [← hBs]
        have hPl3 : LiveE σ3.store P := hPl
        xrun hk
        ·
          xcut (.wbuild σ3 x3 φ3 nm bt b' fvs ss)
          case pre =>
            exact ⟨hWN3 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hbl, ⟨hPne, hPl, hpN⟩, hM2⟩
          case mem =>
            rw [bmem_text W pw hbp]
            simp only [TMem]
            rw [← hBs, ecx, ← eraxE, ← erdiE, match_cells b' bt s.regs.rbp.toBitVec s.regs.r13.toBitVec
              (fvs.map (BitVec.ofNat 32)) (by rw [hlenm, h13]) (by rw [hlenm]; omega)]
            xsep hm
          case meas => omega
        ·
          rename_i hz
          have hr31 : r3 = true := by
            apply hr1b'
            have hne : s3.regs.rax.toBitVec.toNat ≠ 0 := by
              intro h0; apply absurd hz; rw [Bool.not_eq_false, beq_iff_eq]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h0]
            omega
          xcut (.done σ3 x3 φ3 nm P false (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) (BitVec.ofNat 64 bt)
            (BitVec.ofNat 64 b'))
          case pre =>
            refine dpre_of_core L W K P (hWN3 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl) hpN ?_ hPl
            rw [hM2]
            exact under_ok (want_match (hr3.trans hr31))
          case mem =>
            rw [bmem_text W pw hbp]
            simp only [TMem]
            rw [← hBs, ecx, ← eraxE, ← erdiE, match_cells b' bt s.regs.rbp.toBitVec s.regs.r13.toBitVec
              (fvs.map (BitVec.ofNat 32)) (by rw [hlenm, h13]) (by rw [hlenm]; omega)]
            xsep hm
          case meas => omega

set_option maxHeartbeats 8000000 in
/-- `infer_body__lwbuild`: the arrow's body under the variables, compared with the body's type by handle, then by
`defeq`. -/
theorem r_wbuild {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm bt p : Nat) (fvs ss : List Handle) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.wbuild σc xc φc nm bt p fvs ss) := by
  xenter hk
  obtain ⟨hC, hpl, ⟨hPne, hPl, hpN⟩, hM⟩ := hpre
  obtain ⟨hBs, hSs, hnB, hBw, hrspL, hbpN, hlo1, hw1, hw2, harea8, hal0, h32, hbt32⟩ := wcore_facts W hC
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩,
    h13, hfl, hsl, hfvs, hfok, hss, hbt, hn1, hnF, hpi0⟩ := id hC
  subst hpi0
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hp32 : (p : Nat) < 2 ^ 32 := hpl.lt32 hrep.1.wf
  have hbt32' : (bt : Nat) < 2 ^ 32 := hbt32
  have hwf := hrep.1.wf
  have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
  have htrL := t.regs.rsp.toBitVec.isLt
  have hlenm : (fvs.map (BitVec.ofNat 32)).length = nm := by rw [List.length_map, hfl]
  have hvs : fvs ≠ [] := by intro h; rw [h] at hfl; simp at hfl; omega
  have hxc := range_cells p s.regs.rbp.toBitVec s.regs.r13.toBitVec (fvs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  have hpt : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; omega
  have hbtt : (BitVec.ofNat 64 bt).toNat = bt := by rw [BitVec.toNat_ofNat]; omega
  rw [bmem_text W pw hbp]
  simp only [TMem]
  rw [← hBs, hxc]
  xrun hk
  xcallK hrc with ({ y with
      x := xc, σ := σc, φ := φc,
      a := (⟨p, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, fvs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨⟨hpt, rfl, ?_, rfl, ?_, dec_of_live hwf hpl, dec_of_live32 hwf hfvs h32⟩, hfok.ok.closed hwf h32, Or.inl rfl⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [hlenm, h13]
    · show 4 * (fvs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
  case hrep => exact hrep
  case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnir; omega
  case hacc => exact hacc.of_geom hG
  case hxacc =>
    show RdOK _ (4 * (fvs.map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hw2 ?_
    rw [hlenm]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
    omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hv1 : (v1 : Nat) < 2 ^ 32 := hl1.lt32 hrep1.1.wf
    have hm1' : instListRevHF2 p fvs.toArray 0 σc = .ok (v1, σ1) := by
      rw [← range_model p (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
    have hWN1 : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → Kept t q →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 →
        q.regs.r13 = s.regs.r13 → WCore W n y t false ty b σ1 x1 φ1 nm bt fvs ss q :=
      fun q e1 e2 e3 e4 e5 e6 e7 e8 => wcore_next W hC hrep1 hgeo1 hext1 hφ1 hext1_pk (hfok.step (hcf.strict hrep) (instRev_store hm1') hext1) e1 e2 e3 e4 e5 e6 e7 e8
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
    have hbt1 : LiveE σ1.store bt := hbt.ext hext1
    have hPl1 : LiveE σ1.store P := hPl.ext hext1
    have hcmp : ∀ {b1 : Bool}, (BitVec.setWidth 32 (BitVec.ofNat 64 bt) == BitVec.setWidth 32 s1.regs.rax.toBitVec) = b1 →
        (b1 = true ↔ bt = v1) := by
      intro b1 h
      have e1 : (BitVec.setWidth 32 (BitVec.ofNat 64 bt)).toNat = bt := by
        rw [BitVec.toNat_setWidth, hbtt, Nat.mod_eq_of_lt hbt32']
      have e2 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v1 := by
        rw [BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hv1]
      rw [← h, beq_iff_eq]
      constructor
      · intro he
        rw [← e1, he]; exact e2
      · intro he
        apply BitVec.eq_of_toNat_eq
        rw [e1, e2]; exact he
    xrun hk
    ·
      rename_i hne
      have hne' : bt ≠ v1 := fun h => by simpa using (hcmp hne).2 h
      have hM2 := hM.trans (under_congr (want_built (k := K y.fe n y.e) (d := y.a.d) (P := P) (n := nm) (stk := ss.reverse)
        hrep.1.wf2 hvs hm1' hne'))
      xcallK hKM.defeq with ({ y with
          x := x1, σ := σ1, φ := φ1, a := (⟨bt, v1, y.a.d + nm⟩ : HHD) } :
            KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (frame := F2)
      case hmem =>
        simp only [KAt, bKCells_eq]
        rw [← hBs]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs =>
        refine ⟨hbtt, zx32 hr1 hv1, ?_, hbt1, hl1⟩
        show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + nm
        simp only [BitVec.toNat_add, h12, h13]
        omega
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hslack
      case hneed => exact hlo0
      case hacc => exact hacc.of_geom (hG.trans hgeo1)
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s2 r2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        replace hres2 : s2.regs.rax.toBitVec.toNat = r2.toNat := hres2
        have hWN2 : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → Kept t q →
            q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 →
            q.regs.r13 = s.regs.r13 → WCore W n y t false ty b σ2 x2 φ2 nm bt fvs ss q :=
          fun q e1 e2 e3 e4 e5 e6 e7 e8 =>
            wcore_next W (hWN1 q e1 e2 e3 e4 e5 e6 e7 e8) hrep2 hgeo2 hext2 hφ2 hext2_pk ((hfok.step (hcf.strict hrep) (instRev_store hm1') hext1).keep
              (((hSt y.fe y.e).defeq _ _ _).kept (hcf.strict hrep1) hm2) (by rw [hfl]; exact Nat.le_refl _) hext2) rfl rfl e3 e4 rfl rfl rfl rfl
        have hM3 := hM2.trans (under_congr (bok hm2))
        simp only [KAt, bKCells_eq]
        rw [← hBs]
        xrun hk
        ·
          rename_i hz
          have hr2f : r2 = false := by
            cases r2 with
            | false => rfl
            | true =>
              exfalso
              have := congrArg BitVec.toNat hz
              simp [BitVec.toNat_setWidth, hres2] at this
          subst hr2f
          xcut (.lclose σ2 x2 φ2 nm bt fvs ss (BitVec.ofNat 64 bt) (BitVec.ofNat 64 p))
          case pre =>
            exact ⟨hWN2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hbtt, hM3⟩
          case mem =>
            rw [bmem_text W pw hbp]
            simp only [TMem]
            rw [← hBs, hxc]
            xsep hm
        ·
          have hz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          have hr2t : r2 = true := by
            cases r2 with
            | true => rfl
            | false =>
              exfalso
              apply ne_of_beq_false hz
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, hres2]
          subst hr2t
          xcut (.done σ2 x2 φ2 nm P true (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) (BitVec.ofNat 64 bt)
            (BitVec.ofNat 64 p))
          case pre =>
            refine dpre_of_core L W K P (hWN2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl) ?_ (hM3.trans (under_ok rfl))
              (hPl1.ext hext2)
            have hPl32 : (P : Nat) < 2 ^ 32 := hPl.lt32 hrep.1.wf
            show (4294967296#64 ||| pw).toNat = P + 1 * 2 ^ 32
            have hor := Nat.two_pow_add_eq_or_of_lt hPl32 1
            rw [BitVec.toNat_or, hpN, show (4294967296#64).toNat = 2 ^ 32 * 1 from rfl, ← hor]
            omega
          case mem =>
            rw [bmem_text W pw hbp]
            simp only [TMem]
            rw [← hBs, hxc]
            xsep hm
    ·
      rename_i heq
      have heq' : bt = v1 := (hcmp (b1 := true) (by rw [beq_iff_eq]; exact heq)).1 rfl
      subst heq'
      have hM2 := hM.trans (under_ok (want_same (k := K y.fe n y.e) (d := y.a.d) (P := P) (n := nm) (stk := ss.reverse)
        hrep.1.wf2 hvs hm1'))
      xcut (.done σ1 x1 φ1 nm P false (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) (BitVec.ofNat 64 bt)
        (BitVec.ofNat 64 p))
      case pre =>
        exact dpre_of_core L W K P (hWN1 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl) hpN hM2 hPl1
      case mem =>
        rw [bmem_text W pw hbp]
        simp only [TMem]
        rw [← hBs, hxc]
        xsep hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Leaf
