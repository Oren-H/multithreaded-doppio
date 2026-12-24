import ConLecheX86.F2.Prove.Head.RoomR
import ConLecheX86.F2.Prove.Head.Ends
import ConLecheX86.F2.Prove.F7.Whnf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq live_facts end_any)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

omit [XHost] in
/-- A handle kept in the lower half. -/
theorem lo_of {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem view_okE {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  unfold viewE
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]; rfl

omit [XHost] in
theorem lit_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    M3c.isLitH h σ = .ok ((match v with | .natLit _ | .strLit _ => true | _ => false), σ) := by
  unfold M3c.isLitH
  rw [runBind (show viewE h σ = .ok (v, σ) from view_okE hv)]
  cases v <;> rfl

/-- The first two calls of the round, asked with the area's room given back. -/
theorem old_run {s : MS} {σ σ1 σ2 : RState} {e1 : Handle} {o : Option Handle} (hn : ¬ s.n = 0)
    (h1 : (K y.fe n y.e).whnfCore false y.a.d s.t (gvS σ) = .ok (e1, σ1)) (h2 : M3c.reduceNatHMkF2 (K y.fe n y.e) y.fe y.a.d e1 σ1 = .ok (o, σ2)) :
    rOldF2 (runP K C n y) s σ = (match o with
      | some v => takeM >>= fun _ => M3c.isLitH v >>= fun b => if b = true then pure (Lab.ret false, { s with t := v, n := s.n - 1 })
          else pure (Lab.again, { s with t := v, n := s.n - 1 })
      | none => M3c.unfoldDefinitionHF2 y.fe e1 >>= fun o => match o with
        | some v => takeM >>= fun _ => pure (Lab.again, { s with t := v, n := s.n - 1 })
        | none => takeM >>= fun _ => pure (Lab.ret false, { s with t := e1, n := s.n - 1 }) : RM Next) σ2 := by
  unfold rOldF2
  rw [ite_eq_right hn]
  show (giveM >>= _) σ = _
  rw [giveM_bind]
  show ((K y.fe n y.e).whnfCore false y.a.d s.t >>= _) (gvS σ) = _
  rw [runBind h1]
  show (M3c.reduceNatHMkF2 (K y.fe n y.e) y.fe y.a.d e1 >>= _) σ1 = _
  rw [runBind h2]
  cases o <;> rfl

/-- **The memory behind the round's questions** is the memory at a label with a dead area: the image `x'` stands at the lower top. -/
theorem memD_back {x' : KImg (KView.withEnv W)} {φ' : Nat} {w : HW} {s' : MS} {σ' : RState} (hb : b.toNat + 24880 < 2 ^ 64)
    (hle : b.toNat + 24880 ≤ (hs.stk x').lim.toNat) (htop : (hs.stk x').top = b + 136#64) :
    KCells (KView.withEnv W) y.S y.B x' ∗ memRegion (b + 128#64) 8 ∗ KnotWords y.S y.lim φ' y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ HwC b w ∗ (WFrame ra t ∗ R) ⊢
      MemD hs y R ra t b ⟨s', σ', hs.setTop x' (b + 24880#64), φ', w⟩ := by
  refine Entails.sepExists_right (b + 136#64) ?_
  have hx : hs.setTop (hs.setTop x' (b + 24880#64)) (b + 136#64) = x' := by rw [hs.setTop_setTop, ← htop, hs.setTop_self]
  have hl : (hs.stk (hs.setTop x' (b + 24880#64))).lim = (hs.stk x').lim := by rw [hs.stk_setTop]
  have ht : (hs.stk (hs.setTop x' (b + 24880#64))).top = b + 24880#64 := by rw [hs.stk_setTop]
  have hc := room_cells hs (S := y.S) (B := y.B) (x := hs.setTop x' (b + 24880#64)) hb (by rw [hl]; exact hle)
  rw [hx] at hc
  dsimp only
  rw [ht]
  refine Entails.of_eq ?_
  have e : ∀ P1 P2 P3 P4 P5 P6 : SepProp, P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 = (P1 ∗ P2) ∗ (P3 ∗ P4 ∗ P5 ∗ P6) := by intros; ac_rfl
  rw [e, ← hc]
  ac_rfl

set_option maxHeartbeats 16000000 in
theorem r_old {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) {nr nu : Nat} (hnr : nr + 48 ≤ cStackSlack) (hnu : nu + 48 ≤ cStackSlack)
    (hrn : (ConLecheX86.F2.Prove.F7.Whnf.rnC (KView.withEnv W) K nr n).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hud : (ConLecheX86.F2.Prove.F7.Whnf.udC (KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def")) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .old g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .old g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t := h.head
  have hl : LiveE g.σ.store g.s.t := live_of_dec h.safe.at'.1
  obtain ⟨-, h3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp (u := 0) (by decide)
  have hφ64 : g.φ < 2 ^ 64 := by have := h.fuel; have := h.run.top; unfold fuelTop at *; omega
  have hdw : g.w.d.toNat = y.a.d := by rw [h.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
  have hfin : ∀ (l' : Lab) (v : Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat), (l' = .again ∨ l' = .ret false) →
      rOldF2 (runP K C n y) g.s g.σ = .ok ((l', { g.s with t := v, n := g.s.n - 1 }), σ') → LiveE σ'.store v → KRep (KView.withEnv W) y.fe x' σ' →
      KGeom (KView.withEnv W) g.x x' → g.σ.store.Ext σ'.store → φ' + 2 ≤ g.φ → KPadsKept g.σ.store σ'.store g.x.img x'.img →
      ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
        (l' = .again → q.regs.rbx.toBitVec = BitVec.ofNat 64 v) → (l' = .ret false → q.regs.rax.toBitVec = BitVec.ofNat 64 v ∧ q.regs.rdx.toBitVec = 0#64) →
        Did L K C wm n y t s.regs.rbp.toBitVec .old g l' ⟨{ g.s with t := v, n := g.s.n - 1 }, σ', x', φ', g.w⟩ q := by
    intro l' v σ' x' φ' hl' hrun hlv hrep hgeo hext hφ hpk q e1 e2 e3 e4 e5 e6 e7
    refine { step := hrun, live := hlv, paid := fun _ => hφ, round := (fun e => by cases e), rbp := (by rw [e1]), rsp := (by rw [e2]; exact h.rsp), df := e5,
             r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15), head := ?_, hw := ?_, note := ?_, rep := hrep, geom := hgeo, ext := hext,
             fuel := Nat.le_trans (Nat.le_add_right _ 2) hφ, pads := hpk }
    · rcases hl' with rfl | rfl
      · exact e6 rfl
      · exact e7 rfl
    · have := h.hw.relab (l' := l') (by decide) (by rcases hl' with rfl | rfl <;> exact fun _ => trivial) (by decide) (by rcases hl' with rfl | rfl <;> decide)
      exact { this with }
    · rcases hl' with rfl | rfl <;> trivial
  have hb := h.run.acc.2
  have htop : (hs.stk g.x).top = s.regs.rbp.toBitVec + 24880#64 := by rw [hs.stk_geom h.geom]; exact h.run.stk
  have hle : s.regs.rbp.toBitVec.toNat + 24880 ≤ (hs.stk g.x).lim.toNat := by
    have h1 := (hs.acc h.acc.2.2.2.2).1
    rw [show hs.get g.x.kept = hs.stk g.x from rfl, htop, at24880 hb] at h1; exact h1
  have hrep0 := room_give hs hb hle htop h.rep
  have hacc0 := room_acc hs h.run.acc h.run.low h.run.al8 hle htop h.acc
  have hl0 : LiveE (gvS g.σ).store g.s.t := by rw [gvS_store]; exact hl
  have hbk : ∀ {σ' : RState} {x' : KImg (KView.withEnv W)}, KRep (KView.withEnv W) y.fe x' σ' →
      KGeom (KView.withEnv W) (hs.setTop g.x (s.regs.rbp.toBitVec + 136#64)) x' →
      KRep (KView.withEnv W) y.fe (hs.setTop x' (s.regs.rbp.toBitVec + 24880#64)) (tkS σ') ∧
        KGeom (KView.withEnv W) g.x (hs.setTop x' (s.regs.rbp.toBitVec + 24880#64)) ∧ (hs.stk x').top = s.regs.rbp.toBitVec + 136#64 ∧
        s.regs.rbp.toBitVec.toNat + 24880 ≤ (hs.stk x').lim.toNat := by
    intro σ' x' h1 h2
    obtain ⟨k1, k2, k3, -⟩ := room_back hs htop h2
    exact ⟨room_take hs hb k2 h1, k1, k2, by rw [k3]; exact hle⟩
  clear hmem
  refine wpS_exTop fun T => ?_
  rw [htop, ← h14']
  xstep 3
  refine wpS_conseq (M' := SepProp.Satisfies ((KCells (KView.withEnv W) s.regs.r14.toBitVec y.B (hs.setTop g.x (s.regs.rbp.toBitVec + 136#64)) ∗
    memRegion (s.regs.rbp.toBitVec + 128#64) 8) ∗ KnotWords s.regs.r14.toBitVec y.lim g.φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ HwC s.regs.rbp.toBitVec g.w ∗ (WFrame ra t ∗ R)))
    (fun _ hm => SepProp.Satisfies.mono ?_ hm) ?_
  · rw [← room_cells hs hb hle]
    xent
  simp only [HwC, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  xrun hk
  ·
    xend
    exact hend _ _ ⟨.exhausted, h.r14, h.r15, h.df, Kept.intro⟩ (end_any hm (by xent))
  rename_i hlt _
  have hge : 2 ≤ g.φ := by
    have h1 : ¬ (BitVec.ofNat 64 g.φ).toNat < 2 := by
      intro h2
      have h3 : (BitVec.ofNat 64 g.φ).ult 2#64 = true := by rw [BitVec.ult]; simpa using h2
      rw [h3] at hlt; cases hlt
    rw [BitVec.toNat_ofNat] at h1; omega
  have hn0 : ¬ g.s.n = 0 := by have := h.units; omega
  rw [show BitVec.ofNat 64 g.φ - 2#64 = BitVec.ofNat 64 (g.φ - 2) from (ofNat_sub_u hge hφ64).symm]
  xcallK hwc with (⟨y.S, y.B, y.fe, hs.setTop g.x (s.regs.rbp.toBitVec + 136#64), gvS g.σ, g.φ - 2, y.e, y.lo, y.lim, ⟨g.s.t, false, y.a.d⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HFD) (frame := F1)
  case hmem => simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ← h.rsp, ← h14']; xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, rfl, hdw, hl0⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
  case hrep => exact hrep0
  case hn => exact Nat.le_trans (Nat.sub_le _ _) (h.le_n (by decide))
  case htop => exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h.fuel h.run.top)
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact h.df
  case hend =>
    intro ra' a' s1 hg' hm'
    exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
  case hret =>
    intro s1 e1 σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    obtain ⟨hr1, hlv1⟩ : s1.regs.rax.toBitVec.toNat = e1 ∧ LiveE σ1.store e1 := hres1
    obtain ⟨-, i3, -, -, i32⟩ := live_facts hrep1.1 hlv1
    have hlo1 := lo_of hr1 i32
    replace hφ1 : φ1 ≤ g.φ - 2 := hφ1
    replace hrun1 : (K y.fe n y.e).whnfCore false y.a.d g.s.t (gvS g.σ) = .ok (e1, σ1) := hrun1
    rw [gvS_store] at hext1 hpk1
    replace hpk1 : KPadsKept g.σ.store σ1.store g.x.img x1.img := hpk1
    simp only [KAt]
    xrun hk
    xcallK hrn with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨e1, y.a.d⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HD) (frame := F2)
    case hmem => simp only [KAt]; xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, hdw, hlv1⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = e1
      rw [hlo1, BitVec.toNat_ofNat]; omega
    case hrep => exact hrep1
    case hn => show φ1 ≤ n; have := h.le_n (by decide); omega
    case htop => show φ1 ≤ fuelTop; have := h.fuel; have := h.run.top; omega
    case hlo => exact h.run.slack
    case hneed => exact (h.stk h.rsp hnr).2.1
    case hacc => exact KAcc.of_geom hacc0 hgeo1
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact h.df
    case hend =>
      intro ra' a' s1 hg' hm'
      exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
    case hret =>
      intro s2 o σ2 x2 φ2 hrun2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
      replace hφ2 : φ2 ≤ φ1 := hφ2
      replace hrun2 : M3c.reduceNatHMkF2 (K y.fe n y.e) y.fe y.a.d e1 σ1 = .ok (o, σ2) := hrun2
      have hgeo12 := KGeom.trans hgeo1 hgeo2
      have hext12 := hext1.trans hext2
      have hpk12 := KPadsKept.trans hext1 hext2 hpk1 hpk2
      have hacc2 := KAcc.of_geom hacc0 hgeo12
      obtain ⟨hrep2', hgeo2', htop2, hle2⟩ := hbk hrep2 hgeo12
      have hext2' : g.σ.store.Ext (tkS σ2).store := by rw [tkS_store]; exact hext12
      have hpk2' : KPadsKept g.σ.store (tkS σ2).store g.x.img (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)).img := by rw [tkS_store]; exact hpk12
      have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := h15' ▸ hacc2.1.2.1
      cases o with
      | some v =>
        obtain ⟨hr2, hlv2⟩ : s2.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
        obtain ⟨j0, j3, -, -, j32⟩ := live_facts hrep2.1 hlv2
        have hlo2 := lo_of hr2 j32
        have hvn : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
        obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.1 hlv2
        have ht : BitVec.setWidth 32 (BitVec.setWidth 8 (x2.img.us.getD v 0#32)) = BitVec.ofNat 32 (tagOf (.e vv)) :=
          ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val hrep2.1.arena hvv
        have hlv2' : LiveE (tkS σ2).store v := by rw [tkS_store]; exact hlv2
        have hr2' : s2.regs.rax.toBitVec.toNat = v := hr2
        have hlit : BitVec.ofNat 32 (tagOf (.e vv)) = 9#32 ∨ BitVec.ofNat 32 (tagOf (.e vv)) = 10#32 →
            rOldF2 (runP K C n y) g.s g.σ = .ok ((.ret false, { g.s with t := v, n := g.s.n - 1 }), tkS σ2) := by
          intro hc
          refine (old_run hn0 hrun1 hrun2).trans ?_
          dsimp only
          rw [takeM_bind, runBind (lit_run (σ := tkS σ2) (by rw [tkS_store]; exact hvv))]
          cases vv <;> first | rfl | (exfalso; revert hc; simp [tagOf]; done)
        simp only [KAt, KCells_eq]
        rw [← h15', ← h14']
        xrun hk
        · rename_i a2 a3
          rw [hlo2, hvn, ht] at a2 a3
          have hrun3 : rOldF2 (runP K C n y) g.s g.σ = .ok ((.again, { g.s with t := v, n := g.s.n - 1 }), tkS σ2) := by
            refine (old_run hn0 hrun1 hrun2).trans ?_
            dsimp only
            rw [takeM_bind, runBind (lit_run (σ := tkS σ2) (by rw [tkS_store]; exact hvv))]
            cases vv <;> first | rfl | (exfalso; revert a2 a3; simp [tagOf]; done)
          have hd := hfin .again v (tkS σ2) (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)) φ2 (.inl rfl) hrun3 hlv2' hrep2' hgeo2' hext2' (by omega) hpk2'
          xcut (.lab .again ⟨{ g.s with t := v, n := g.s.n - 1 }, tkS σ2, (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)), φ2, g.w⟩)
          case pre =>
            refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
            all_goals first | rfl | exact h.df | exact fun _ => hlo2 | (intro e; cases e; done)
          case mem =>
            refine SepProp.Satisfies.mono (memD_back (hs := hs) hb hle2 htop2) ?_
            simp only [HwC, KCells_eq, ← h.rsp]
            rw [← h15', ← h14']
            xsep hm
          case meas =>
            exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩ } }
              rfl rfl rfl rfl rfl (fun _ => rfl) (fun e => by cases e))).2
        · rename_i a1
          exfalso
          rw [a1] at hr2'
          exact j0 hr2'.symm
        · rename_i a2 _
          rw [hlo2, hvn, ht] at a2
          have hd := hfin (.ret false) v (tkS σ2) (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)) φ2 (.inr rfl) (hlit (.inl a2)) hlv2' hrep2' hgeo2' hext2' (by omega) hpk2'
          xcut (.lab (.ret false) ⟨{ g.s with t := v, n := g.s.n - 1 }, tkS σ2, (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)), φ2, g.w⟩)
          case pre =>
            refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
            all_goals first | rfl | exact h.df | (intro e; cases e; done) | skip
            exact fun _ => ⟨by dsimp only; rw [hlo2], rfl⟩
          case mem =>
            refine SepProp.Satisfies.mono (memD_back (hs := hs) hb hle2 htop2) ?_
            simp only [HwC, KCells_eq, ← h.rsp]
            rw [← h15', ← h14']
            xsep hm
          case meas =>
            exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with df := false, regs := { s.regs with rax := ⟨BitVec.ofNat 64 v⟩, rdx := ⟨0#64⟩ } }
              rfl rfl rfl rfl rfl (fun e => by cases e) (fun _ => ⟨rfl, rfl⟩))).2
        · rename_i a2 _
          rw [hlo2, hvn, ht] at a2
          have hd := hfin (.ret false) v (tkS σ2) (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)) φ2 (.inr rfl) (hlit (.inr a2)) hlv2' hrep2' hgeo2' hext2' (by omega) hpk2'
          xcut (.lab (.ret false) ⟨{ g.s with t := v, n := g.s.n - 1 }, tkS σ2, (hs.setTop x2 (s.regs.rbp.toBitVec + 24880#64)), φ2, g.w⟩)
          case pre =>
            refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
            all_goals first | rfl | exact h.df | (intro e; cases e; done) | skip
            exact fun _ => ⟨by dsimp only; rw [hlo2], rfl⟩
          case mem =>
            refine SepProp.Satisfies.mono (memD_back (hs := hs) hb hle2 htop2) ?_
            simp only [HwC, KCells_eq, ← h.rsp]
            rw [← h15', ← h14']
            xsep hm
          case meas =>
            exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with df := false, regs := { s.regs with rax := ⟨BitVec.ofNat 64 v⟩, rdx := ⟨0#64⟩ } }
              rfl rfl rfl rfl rfl (fun e => by cases e) (fun _ => ⟨rfl, rfl⟩))).2
      | none =>
        have hr2 : s2.regs.rax.toBitVec.toNat = 0 := hres2
        have hlv12 : LiveE σ2.store e1 := hlv1.ext hext2
        simp only [KAt]
        xrun hk
        · rename_i a1
          exfalso
          have : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hr2
          rw [this] at a1; simp at a1
        xcallK hud with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, e1⟩ : KArgs (KView.withEnv W) Handle) (frame := F3)
        case hmem => simp only [KAt]; xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs =>
          refine ⟨?_, hlv12⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = e1
          rw [hlo1, BitVec.toNat_ofNat]; omega
        case hrep => exact hrep2
        case hn => show φ2 ≤ fuelTop; have := h.fuel; have := h.run.top; omega
        case htop => show φ2 ≤ fuelTop; have := h.fuel; have := h.run.top; omega
        case hlo => exact h.run.slack
        case hneed => exact (h.stk h.rsp hnu).2.1
        case hacc => exact hacc2
        case hxacc => trivial
        case harea => exact harea
        case hal => exact hal
        case hdf => first | rfl | exact h.df
        case hend =>
          intro ra' a' s1 hg' hm'
          exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
        case hret =>
          intro s3 o3 σ3 x3 φ3 hrun3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
          replace hφ3 : φ3 ≤ φ2 := hφ3
          replace hrun3 : M3c.unfoldDefinitionHF2 y.fe e1 σ2 = .ok (o3, σ3) := hrun3
          have hgeo13 := KGeom.trans hgeo12 hgeo3
          have hext13 := hext12.trans hext3
          have hpk13 := KPadsKept.trans hext12 hext3 hpk12 hpk3
          obtain ⟨hrep3', hgeo3', htop3, hle3⟩ := hbk hrep3 hgeo13
          have hext3' : g.σ.store.Ext (tkS σ3).store := by rw [tkS_store]; exact hext13
          have hpk3' : KPadsKept g.σ.store (tkS σ3).store g.x.img (hs.setTop x3 (s.regs.rbp.toBitVec + 24880#64)).img := by rw [tkS_store]; exact hpk13
          simp only [KAt]
          cases o3 with
          | some v =>
            obtain ⟨hr3, hlv3⟩ : s3.regs.rax.toBitVec.toNat = v ∧ LiveE σ3.store v := hres3
            obtain ⟨j0, j3, -, -, j32⟩ := live_facts hrep3.1 hlv3
            have hlo3 := lo_of hr3 j32
            have hr3' : s3.regs.rax.toBitVec.toNat = v := hr3
            have hrun4 : rOldF2 (runP K C n y) g.s g.σ = .ok ((.again, { g.s with t := v, n := g.s.n - 1 }), tkS σ3) := by
              refine (old_run hn0 hrun1 hrun2).trans ?_
              dsimp only
              rw [runBind hrun3]; rfl
            have hd := hfin .again v (tkS σ3) (hs.setTop x3 (s.regs.rbp.toBitVec + 24880#64)) φ3 (.inl rfl) hrun4 (by rw [tkS_store]; exact hlv3) hrep3' hgeo3' hext3' (by omega) hpk3'
            xrun hk
            · xcut (.lab .again ⟨{ g.s with t := v, n := g.s.n - 1 }, tkS σ3, (hs.setTop x3 (s.regs.rbp.toBitVec + 24880#64)), φ3, g.w⟩)
              case pre =>
                refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
                all_goals first | rfl | exact h.df | exact fun _ => hlo3 | (intro e; cases e; done)
              case mem =>
                refine SepProp.Satisfies.mono (memD_back (hs := hs) hb hle3 htop3) ?_
                simp only [HwC, ← h.rsp]
                xsep hm
              case meas =>
                exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩ } }
                  rfl rfl rfl rfl rfl (fun _ => rfl) (fun e => by cases e))).2
            · rename_i a1 _
              exfalso
              rw [a1] at hr3'
              exact j0 hr3'.symm
          | none =>
            have hr3 : s3.regs.rax.toBitVec.toNat = 0 := hres3
            have hrun4 : rOldF2 (runP K C n y) g.s g.σ = .ok ((.ret false, { g.s with t := e1, n := g.s.n - 1 }), tkS σ3) := by
              refine (old_run hn0 hrun1 hrun2).trans ?_
              dsimp only
              rw [runBind hrun3]; rfl
            have hd := hfin (.ret false) e1 (tkS σ3) (hs.setTop x3 (s.regs.rbp.toBitVec + 24880#64)) φ3 (.inr rfl) hrun4 (by rw [tkS_store]; exact hlv12.ext hext3) hrep3' hgeo3' hext3' (by omega) hpk3'
            xrun hk
            · rename_i a1
              exfalso
              have : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hr3
              rw [this] at a1; simp at a1
            · xcut (.lab (.ret false) ⟨{ g.s with t := e1, n := g.s.n - 1 }, tkS σ3, (hs.setTop x3 (s.regs.rbp.toBitVec + 24880#64)), φ3, g.w⟩)
              case pre =>
                refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
                all_goals first | rfl | exact h.df | (intro e; cases e; done) | skip
                exact fun _ => ⟨by dsimp only; rw [hlo1], rfl⟩
              case mem =>
                refine SepProp.Satisfies.mono (memD_back (hs := hs) hb hle3 htop3) ?_
                simp only [HwC, ← h.rsp]
                xsep hm
              case meas =>
                exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with df := false, regs := { s.regs with rax := ⟨BitVec.ofNat 64 e1⟩, rdx := ⟨0#64⟩ } }
                  rfl rfl rfl rfl rfl (fun e => by cases e) (fun _ => ⟨rfl, rfl⟩))).2

end

end ConLecheX86.F2.Prove.Head
