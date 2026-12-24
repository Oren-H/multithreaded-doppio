import ConLecheX86.F2.Prove.Head.DefnBase
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.Env.FindLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

theorem link_found {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : st.node? n = some (.n v)) :
    ((img.us.getD (n + 4) 0#32).toNat = 0 → V.base.findH st n = none) ∧
    ((img.us.getD (n + 4) 0#32).toNat ≠ 0 → ∃ c, V.base.findH st n = some c ∧ V.findV st n = some c ∧
      ConLecheX86.Prove.Env.CRecOK e.ews e.et (img.us.getD (n + 4) 0#32).toNat c) := by
  rw [← ConLecheX86.F2.Prove.Env.nw_toNat]
  refine ⟨fun h => ConLecheX86.F2.Prove.Env.findH_none hr hn h, fun hw => ?_⟩
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf n = k + 1 := ⟨st.declOf n - 1, by lia⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
  have hf : V.base.findH st n = some c := by
    unfold EnvT.findH
    rw [hk1]
    exact hc
  refine ⟨c, hf, ?_, hr.crec k c _ hc hoff⟩
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j (ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc')).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV
  rw [hovl]
  exact hf

/-! ## The model's step at a constant with its link read -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {nm us : Handle}

theorem view_runC {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  simp [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem lsLen_run {u m : Nat} (hu : σ.store.lsLen? u = some m) : Red.lsLen u σ = .ok (m, σ) := by
  simp [Red.lsLen, Red.readS, hu, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem link_run {n : Handle} : linkC P.fe n σ = .ok (P.fe.base.findH σ.store n, σ) := rfl

theorem keptVal_run {c : Handle} : keptVal c σ = .ok (σ.constVal.get? c, σ) := rfl

theorem clink_none (hv : σ.store.viewE? s.t = some (.const nm us)) (ho : P.fe.base.findH σ.store nm = none) :
    rClinkF2 P s σ = .ok ((.hand, s), σ) := by
  unfold rClinkF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [runBind link_run, ho]
  rfl

theorem clink_defn (hv : σ.store.viewE? s.t = some (.const nm us)) {cv : CValH} {x : Handle} {hint : ConLeche.ReducibilityHint}
    (ho : P.fe.base.findH σ.store nm = some (.defnInfo cv x hint)) : rClinkF2 P s σ = rDefnF2 P s us cv x σ := by
  unfold rClinkF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [runBind link_run, ho]

theorem clink_rec (hv : σ.store.viewE? s.t = some (.const nm us)) {c : CInfoH} (ho : P.fe.base.findH σ.store nm = some c)
    (hc : ConLecheX86.Prove.Env.ckOf c = 6) : rClinkF2 P s σ = .ok ((.recr, s), σ) := by
  unfold rClinkF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [runBind link_run, ho]
  cases c <;> simp [ConLecheX86.Prove.Env.ckOf] at hc; rfl

/-- An axiom, a theorem, an inductive type. -/
theorem clink_other (hv : σ.store.viewE? s.t = some (.const nm us)) {c : CInfoH} (ho : P.fe.base.findH σ.store nm = some c)
    (h2 : ConLecheX86.Prove.Env.ckOf c ≠ 2) (h6 : ConLecheX86.Prove.Env.ckOf c ≠ 6) (h5 : ConLecheX86.Prove.Env.ckOf c ≠ 5) :
    rClinkF2 P s σ = .ok ((.stop, s), σ) := by
  unfold rClinkF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [runBind link_run, ho]
  cases c <;> simp [ConLecheX86.Prove.Env.ckOf] at h2 h5 h6 <;> rfl

theorem clink_ctor (hv : σ.store.viewE? s.t = some (.const nm us)) {cv : CValH} {nP nF : Nat} {T : Handle}
    (ho : P.fe.base.findH σ.store nm = some (.ctorInfo cv nP nF T)) :
    rClinkF2 P s σ = .ok ((if M3c.wkIs P.fe nm .natSuccName then (if s.sb - s.a = 1 then .hand else .stop) else if 1 < s.mode ∨ P.want then .ctor else .stop, s), σ) := by
  unfold rClinkF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [runBind link_run, ho]
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl

theorem defn_len {cv : CValH} {x : Handle} {m : Nat} (hl : σ.store.lsLen? us = some m) (hm : m ≠ cv.lps.length) :
    rDefnF2 P s us cv x σ = .ok ((.stop, s), σ) := by
  unfold rDefnF2
  rw [runBind (lsLen_run hl), ite_eq_left hm]; rfl

theorem defn_lim {cv : CValH} {x : Handle} (hl : σ.store.lsLen? us = some cv.lps.length) (hu : s.u = 0) :
    rDefnF2 P s us cv x σ = .ok ((.lim, s), σ) := by
  unfold rDefnF2
  rw [runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_left hu]; rfl

theorem defn_kept {cv : CValH} {x v : Handle} (hl : σ.store.lsLen? us = some cv.lps.length) (hu : s.u ≠ 0) (hk : σ.constVal.get? s.t = some v) :
    rDefnF2 P s us cv x σ = rDefnV { s with u := s.u - 1 } v σ := by
  unfold rDefnF2
  rw [runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_right hu]
  dsimp only
  rw [runBind keptVal_run, hk]

theorem defn_own {cv : CValH} {x : Handle} (hl : σ.store.lsLen? us = some cv.lps.length) (hu : s.u ≠ 0) (hk : σ.constVal.get? s.t = none) :
    rDefnF2 P s us cv x σ = rDefnXF2 P { s with u := s.u - 1 } x σ := by
  unfold rDefnF2
  rw [runBind (lsLen_run hl), ite_eq_right (by simp), ite_eq_right hu]
  dsimp only
  rw [runBind keptVal_run, hk]

end Model

/-! ## The words of a record -/

section Words

variable {ws : List (BitVec 64)} {ob : BitVec 64} {o lim : Nat} {c : CInfoH}

/-- The kind byte, as a compared half word, is the constant's kind. -/
theorem kind32 (hob : ob.toNat = o) (hb : 8 * o < 2 ^ 64) (hcr : ConLecheX86.Prove.Env.CRecOK ws lim o c) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64))).toNat = ConLecheX86.Prove.Env.ckOf c := by
  have hlt : ConLecheX86.Prove.Env.ckOf c < 256 := by cases c <;> simp [ConLecheX86.Prove.Env.ckOf]
  rw [ConLecheX86.Prove.F7.UnfoldDef.kind8 hob hb hcr, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem kind_eq (hob : ob.toNat = o) (hb : 8 * o < 2 ^ 64) (hcr : ConLecheX86.Prove.Env.CRecOK ws lim o c) {k : BitVec 32}
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64)) = k) : ConLecheX86.Prove.Env.ckOf c = k.toNat := by
  rw [← h, kind32 hob hb hcr]

theorem kind_ne (hob : ob.toNat = o) (hb : 8 * o < 2 ^ 64) (hcr : ConLecheX86.Prove.Env.CRecOK ws lim o c) {k : BitVec 32}
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64)) == k) = false) : ConLecheX86.Prove.Env.ckOf c ≠ k.toNat :=
  fun e => beq_eq_false_iff_ne.mp h (BitVec.eq_of_toNat_eq ((kind32 hob hb hcr).trans e))

/-- The distance of two slots. -/
theorem slot_sub (b : BitVec 64) {i j : Nat} (h : i ≤ j) (hj : j ≤ Area.nSlots) : slotAt b j - slotAt b i = BitVec.ofNat 64 (4 * (j - i)) := by
  simp only [Area.nSlots] at hj
  apply BitVec.eq_of_toNat_eq
  simp only [slotAt, Area.off, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  lia

/-- The name in `rdx` is `Nat.succ`'s, by its handle. -/
theorem nat_succ_eq {fe : EnvV} {nm : Handle} {r : BitVec 64} {u : BitVec 32} (hu : u.toNat = fe.wk.get .natSuccName) (hr : r.toNat = nm)
    (h : BitVec.setWidth 32 r = u) (hn : nm < 2 ^ 32 := by assumption) : M3c.wkIs fe nm .natSuccName = true := by
  refine beq_iff_eq.mpr ?_
  rw [← hu, ← h, BitVec.toNat_setWidth, hr]; exact (Nat.mod_eq_of_lt hn).symm

/-- The frame word is a small number. -/
theorem mode_lt16 {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (hA : A.Wf) (h : FrR fe st A b mode) : mode < 2 ^ 16 := by
  cases h with
  | none h => lia
  | frame _ hm => have h1 := hm.hi; have h2 := hA.hi; simp only [Area.recHi] at h2; lia

end Words

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **What the text reads of a name beside its link**: `Nat.succ`'s handle is slot 5 of the constants' area; the flag byte of a name's node, its five low
bits, is 8 or more where the name's number is. -/
def NameOK (W : KView) (C : EnvV → Bool → KnotH → WmFns) : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState}, KRep (KView.withEnv W) fe x σ →
    x.hs.length = 4096 ∧ (x.hs.getD 5 0#32).toNat = fe.wk.get .natSuccName ∧
    ∀ (e : Bool) (k : KnotH) (c : Handle) (v : NodeN), σ.store.node? c = some (.n v) →
      (8 ≤ (x.img.us.getD (c + 5) 0#32).toNat % 32 ↔ 8 ≤ (C fe e k).num c)

/-- **The value kept at a constant's node** is the arena's unit `c + 7` (0: none), a live node. -/
def ValT9 (W : KView) : Prop :=
  ∀ {fe : EnvV} {img : StoreImg2} {kp : W.Kept} {σ : RState}, W.keptOK fe img kp σ → ∀ c n us, σ.store.viewE? c = some (.const n us) →
    ((img.us.getD (c + 7) 0#32).toNat = 0 → σ.constVal.get? c = none) ∧
    ((img.us.getD (c + 7) 0#32).toNat ≠ 0 → σ.constVal.get? c = some (img.us.getD (c + 7) 0#32).toNat ∧ LiveE σ.store (img.us.getD (c + 7) 0#32).toNat)

set_option maxHeartbeats 4000000 in
theorem r_clink {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop}
    (hNm : NameOK W C) (g : G W)
    (hD : ∀ {n₀ : Nat} {q₀ : MachineData}, Facts L hs K C wm n y t b M .clink g q₀ → wmMeas g.σ.store g.φ .clink g.s ≤ n₀ + 1 →
      ∀ i, (dcuts L K C wm n y R ra t b .clink g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) i) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .clink g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .clink g s := hpre
  have hbp := h.rbp
  subst hbp
  obtain ⟨hbx, h13, h12, nm, us, hcst, hdx⟩ := h.head
  have hacc := h.acc
  have h15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have h14 : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hok := h.rep.1
  obtain ⟨-, -, -, hend, ht32⟩ := live_facts2 hok hcst
  obtain ⟨⟨vN, hvN⟩, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hcst
  have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hdxN : s.regs.rdx.toBitVec.toNat = nm := by rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hn32 (by decide))
  have hdl : s.regs.rdx.toBitVec.toNat + 4 < g.x.img.us.length := by rw [hdxN]; lia
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ.store y.fe g.x.img g.x.env) h.rep.2.2.1.rep
  obtain ⟨hl0, hl1⟩ := link_found henv hvN
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  have hlive : LiveE g.σ.store g.s.t := Option.isSome_iff_exists.mpr ⟨_, hcst⟩
  have hw0 := h.hw
  have hw1 : ∀ {l' : Lab}, l' ≠ .ldisp → HwOK (runP K C n y) s.regs.rbp.toBitVec l' g.s g.w := fun hl =>
    { d := hw0.d, want := hw0.want, sn := hw0.sn, i := hw0.i, mode := hw0.mode, rk := hw0.rk, sb := fun _ => hw0.sb (by simp), nx := fun _ => hw0.nx (by simp)
      c := fun _ => (hw0.c (by simp)).elim .inl fun h => absurd h.1 (by simp [Lab.looseC])
      u := fun _ => (hw0.u (by simp)).elim .inl fun h => absurd h.1 (by simp)
      l := fun h => absurd h hl }
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia
  have hrdE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  obtain ⟨hhs, hsucc, -⟩ := hNm h.rep
  have hrdH : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := by
    rw [h14]
    refine RdOK.within hacc.2.2.2.1 ?_
    rw [hhs, show y.S + 8212#64 - (y.S + 8192#64) = 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl] at hmem ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hmem ⊢
  rw [← h15, ← h14] at hmem ⊢
  have hmid := h.mid (by simp) hbx h13 h12 ⟨_, _, hcst⟩ (hw1 (by simp)) h.note (q' := s) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩
  xstep 4
  ·
    rename_i hz
    have h0 : (g.x.img.us.getD (nm + 4) 0#32).toNat = 0 := by rw [← hdxN, hz]; rfl
    refine exit_lab hK hF h (Nat.le_succ _) .hand rfl ?_
    intro m' hm'
    refine ⟨g, hmid.did (l' := .hand) (s' := g.s) (w' := g.w) (clink_none hcst (hl0 h0)) hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hw1 (by simp)), ?_⟩
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    exact hm'
  · rename_i hnz
    have hne : (g.x.img.us.getD (nm + 4) 0#32).toNat ≠ 0 := by
      rw [← hdxN]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    obtain ⟨c, hfc, hfv, hcr⟩ := hl1 hne
    have hob : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32)).toNat = (g.x.img.us.getD (nm + 4) 0#32).toNat := by
      rw [hdxN, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    have hole := hcr.1
    have hetl := henv.et_le
    have hcap := henv.ews_cap
    have hidx0 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32) * 8#64).toNat / 8 < g.x.env.ews.length := by
      rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
    have hb8 : 8 * (g.x.img.us.getD (nm + 4) 0#32).toNat < 2 ^ 64 := by lia
    have hrec : RecAt g.x.env c (g.x.env.eb + BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32) * 8#64) g.x.env.eb :=
      ⟨_, by rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, hdxN], rfl, hcr⟩
    have hm64 := mode_lt16 h.safe.wf h.safe.fr
    have hmw : g.w.mode = BitVec.ofNat 64 g.s.mode := hw0.mode
    have hww : g.w.want = BitVec.ofNat 64 y.a.want.toNat := hw0.want
    have hdiff : g.w.sb - s.regs.r13.toBitVec = BitVec.ofNat 64 (4 * (g.s.sb - g.s.a)) := by
      rw [hw0.sb (by simp), h13]; exact slot_sub _ h.safe.a h.safe.sb
    have hsbN := h.safe.sb
    xrun hk stops ["wm_run__defn", "wm_run__defn_v", "wm_run__defn_x"]
    ·
      rename_i hk2
      obtain ⟨cv, x, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (kind_eq hob hb8 hcr hk2)
      have hlx : LiveE g.σ.store x := ConLecheX86.Prove.F7.liveE_of_decodeE (h.rep.2.2.1.decs.val hfv rfl)
      refine exit_runs fun m' hm' => ?_
      refine (dcuts L K C wm n y R ra t _ .clink g).runs_label (hD h (Nat.le_succ _)) (.d g us cv x hint) rfl ⟨?_, hlx, hrec, h.safe.u, nm, hcst⟩ ?_
      · exact hmid.next (clink_defn hcst hfc) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩
      · show m' ⊨ Mem y R ra t _ g
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← h15, ← h14]
        exact hm'
    ·
      rename_i h2 h6
      have h6' := kind_eq hob hb8 hcr h6
      have hr6 := clink_rec (P := runP K C n y) hcst hfc h6'
      obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_rec.mp h6'
      refine exit_lab hK hF h (Nat.le_succ _) .recr rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .recr) (s' := g.s) (w' := g.w) hr6 hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, nm, us, cv, mI, rP, isK, rules, hcst, hfc, hrec⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5
      refine exit_lab hK hF h (Nat.le_succ _) .stop rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .stop) (s' := g.s) (w' := g.w) (clink_other hcst hfc (kind_ne hob hb8 hcr h2) (kind_ne hob hb8 hcr h6) (kind_ne hob hb8 hcr h5)) hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5 hs5 hmo
      obtain ⟨cv, nP, nF, T, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.mp (kind_eq hob hb8 hcr h5)
      have hrun := clink_ctor (P := runP K C n y) hcst hfc
      have hns : M3c.wkIs y.fe nm .natSuccName = false := by
        refine beq_eq_false_iff_ne.mpr fun e => beq_eq_false_iff_ne.mp hs5 ?_
        apply BitVec.eq_of_toNat_eq
        rw [hsucc, ← e, BitVec.toNat_setWidth, hdxN]; exact Nat.mod_eq_of_lt hn32
      have hmo' : 1 < g.s.mode := by
        rw [hmw] at hmo
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hmo; lia
      rw [show M3c.wkIs (runP K C n y).fe nm .natSuccName = false from hns, ite_eq_right (by simp), ite_eq_left (.inl hmo')] at hrun
      refine exit_lab hK hF h (Nat.le_succ _) .ctor rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .ctor) (s' := g.s) (w' := g.w) hrun hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, nm, us, cv, nP, nF, T, hcst, hfc, hrec, hdx, hdiff, .inl hmo'⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5 hs5 hmo hwa
      obtain ⟨cv, nP, nF, T, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.mp (kind_eq hob hb8 hcr h5)
      have hrun := clink_ctor (P := runP K C n y) hcst hfc
      have hns : M3c.wkIs y.fe nm .natSuccName = false := by
        refine beq_eq_false_iff_ne.mpr fun e => beq_eq_false_iff_ne.mp hs5 ?_
        apply BitVec.eq_of_toNat_eq
        rw [hsucc, ← e, BitVec.toNat_setWidth, hdxN]; exact Nat.mod_eq_of_lt hn32
      have hwa' : y.a.want = true := by
        rw [hww] at hwa
        cases hy : y.a.want with
        | true => rfl
        | false => rw [hy] at hwa; exact absurd hwa (by decide)
      rw [show M3c.wkIs (runP K C n y).fe nm .natSuccName = false from hns, ite_eq_right (by simp), ite_eq_left (.inr hwa')] at hrun
      refine exit_lab hK hF h (Nat.le_succ _) .ctor rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .ctor) (s' := g.s) (w' := g.w) hrun hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, nm, us, cv, nP, nF, T, hcst, hfc, hrec, hdx, hdiff, .inr hwa'⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5 hs5 hmo hwa
      obtain ⟨cv, nP, nF, T, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.mp (kind_eq hob hb8 hcr h5)
      have hrun := clink_ctor (P := runP K C n y) hcst hfc
      have hns : M3c.wkIs y.fe nm .natSuccName = false := by
        refine beq_eq_false_iff_ne.mpr fun e => beq_eq_false_iff_ne.mp hs5 ?_
        apply BitVec.eq_of_toNat_eq
        rw [hsucc, ← e, BitVec.toNat_setWidth, hdxN]; exact Nat.mod_eq_of_lt hn32
      have hmo' : ¬ (1 < g.s.mode ∨ (runP K C n y).want = true) := by
        rintro (hx | hx)
        · rw [hmw] at hmo
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hmo; lia
        · rw [hww, show y.a.want = true from hx] at hwa; exact absurd hwa (by decide)
      rw [show M3c.wkIs (runP K C n y).fe nm .natSuccName = false from hns, ite_eq_right (by simp), ite_eq_right hmo'] at hrun
      refine exit_lab hK hF h (Nat.le_succ _) .stop rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .stop) (s' := g.s) (w' := g.w) hrun hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5 hs5 h4
      obtain ⟨cv, nP, nF, T, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.mp (kind_eq hob hb8 hcr h5)
      have hrun := clink_ctor (P := runP K C n y) hcst hfc
      have hns := nat_succ_eq hsucc hdxN hs5
      have h1 : g.s.sb - g.s.a = 1 := by
        rw [hdiff] at h4
        have := congrArg BitVec.toNat h4
        simp only [BitVec.toNat_ofNat, Area.nSlots] at this hsbN; lia
      rw [show M3c.wkIs (runP K C n y).fe nm .natSuccName = true from hns, ite_eq_left rfl, ite_eq_left h1] at hrun
      refine exit_lab hK hF h (Nat.le_succ _) .hand rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .hand) (s' := g.s) (w' := g.w) hrun hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'
    ·
      rename_i h2 h6 h5 hs5 h4
      obtain ⟨cv, nP, nF, T, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.mp (kind_eq hob hb8 hcr h5)
      have hrun := clink_ctor (P := runP K C n y) hcst hfc
      have hns := nat_succ_eq hsucc hdxN hs5
      have h1 : g.s.sb - g.s.a ≠ 1 := by
        intro e
        rw [hdiff, e] at h4; exact absurd h4 (by decide)
      rw [show M3c.wkIs (runP K C n y).fe nm .natSuccName = true from hns, ite_eq_left rfl, ite_eq_right h1] at hrun
      refine exit_lab hK hF h (Nat.le_succ _) .stop rfl ?_
      intro m' hm'
      refine ⟨g, hmid.did (l' := .stop) (s' := g.s) (w' := g.w) hrun hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hw1 (by simp)), ?_⟩
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      exact hm'

end

end ConLecheX86.F2.Prove.Head
