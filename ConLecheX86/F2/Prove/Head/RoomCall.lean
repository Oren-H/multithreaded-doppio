import ConLecheX86.F2.Prove.Head.RoomR
import ConLecheX86.F2.Prove.Head.Way

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

variable (hs) in
/-- The memory where the area holds nothing, with the explicit stack's top at `T`. -/
def MemT (T : BitVec 64) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : SepProp :=
  (hs.kRest y.S y.B g.x ∗ ((y.S + 680#64) ↦₆₄ T) ∗ ((y.S + 688#64) ↦₆₄ (hs.stk g.x).lim) ∗
      memRegion (hs.stk g.x).top ((hs.stk g.x).lim.toNat - (hs.stk g.x).top.toNat)) ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b g.w ∗ AreaB b) ∗ (WFrame ra t ∗ R)

variable (hs) in
theorem memT_memD {T : BitVec 64} {g : G W} : MemT hs T y R ra t b g ⊢ MemD hs y R ra t b g := Entails.sepExists_right T (entails_refl _)

theorem Way.stk {l : Lab} {g g' : G W} {q₀ q : MachineData} (w : Way wm y t b g g' q) (h : Facts L hs K C wm n y t b M l g q₀) :
    (hs.stk g'.x).top = b + 24880#64 ∧ b.toNat + 24880 ≤ (hs.stk g'.x).lim.toNat := by
  have e : hs.stk g'.x = hs.stk y.x := hs.stk_geom (KGeom.trans h.geom w.geom)
  have ha := (hs.acc (KAcc.of_geom h.acc w.geom).2.2.2.2).1
  have ha : (hs.stk g'.x).top.toNat ≤ (hs.stk g'.x).lim.toNat := ha
  have h1 : (hs.stk g'.x).top = b + 24880#64 := by rw [e]; exact h.run.stk
  rw [h1, at24880 h.run.acc.2] at ha
  exact ⟨h1, ha⟩

set_option maxHeartbeats 1000000 in
/-- **A routine in the knot form, called with the area's room given back.** -/
theorem wpS_knotR {α β : Type} {sig : KSig α β} {pf : KArgs (KView.withEnv W) α → Prop} {m : α → EnvV → Bool → RM β} {f : Int64}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hf : (rmCP (KView.withEnv W) sig pf m n).Meets 0 f) (a : α) (hx : sig.xcells a = SepProp.emp) (hxa : sig.xacc a) (hu : sig.need + 48 ≤ cStackSlack)
    {l : Lab} (hl : l ≠ .round) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hmem : P ⊢ MemT hs (b + 136#64) y R ra t b g') (hregs : sig.regs (gvS g'.σ) a (callEntry s 0).noMem)
    (hxi : pf ⟨y.S, y.B, y.fe, hs.setTop g'.x (b + 136#64), gvS g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩) (hnt : g'.w.nt = 0#64)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      m a y.fe y.e (gvS g'.σ) = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store → φ' ≤ g'.φ →
      Way wm y t b g { g' with σ := tkS σ', x := x', φ := φ' } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (MemT hs (b + 136#64) y R ra t b { g' with σ := tkS σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := sig.need) hu
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  obtain ⟨htop, hle⟩ := w.stk h
  have hb := h.run.acc.2
  have key : ∀ (x : KImg (KView.withEnv W)) (φ : Nat), (hs.stk x).top = b + 24880#64 → b.toNat + 24880 ≤ (hs.stk x).lim.toNat → ∀ g'' : G W, g''.x = x → g''.φ = φ →
      g''.w = g'.w → MemT hs (b + 136#64) y R ra t b g'' =
        KAt (KView.withEnv W) ⟨y.S, y.B, y.fe, hs.setTop x (b + 136#64), gvS g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩ (hs.setTop x (b + 136#64)) φ (sig.xcells a)
          s.regs.rsp.toBitVec (memRegion (b + 128#64) 8 ∗ HwC b g'.w ∗ (WFrame ra t ∗ R)) := by
    intro x φ e1 e2 g'' g1 g2 g3
    subst g1; subst g2
    have hc := room_cells hs (S := y.S) (B := y.B) (x := g''.x) hb e2
    unfold MemT
    simp only [KAt, hx, SepProp.emp_sepConj]
    rw [w.rsp, g3, e1]
    have r1 : ∀ (P1 P2 P3 P4 P5 P6 : SepProp), P1 ∗ P2 ∗ P3 ∗ (P4 ∗ P5) ∗ P6 = (P1 ∗ P5) ∗ P2 ∗ P3 ∗ P4 ∗ P6 := by intros; ac_rfl
    rw [r1, hc]
    ac_rfl
  refine wpS_callKP (KView.withEnv W) htgt hf ⟨y.S, y.B, y.fe, hs.setTop g'.x (b + 136#64), gvS g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩
    (F := memRegion (b + 128#64) 8 ∗ HwC b g'.w ∗ (WFrame ra t ∗ R)) ?_ h14 h15 hregs hxi (room_give hs hb hle htop w.rep) (Nat.le_trans w.fuel (h.le_n hl))
    (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top) h.run.slack hlo (room_acc hs h.run.acc h.run.low h.run.al8 hle htop (KAcc.of_geom h.acc w.geom)) hxa harea hal w.df ?_ ?_
  · rw [← key g'.x g'.φ htop hle g' rfl rfl rfl]; exact hmem
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    obtain ⟨k1, k2, k3, k4⟩ := room_back hs htop h4
    have k5 : (hs.stk (hs.setTop x' (b + 24880#64))).top = b + 24880#64 := by rw [hs.stk_setTop]
    have k6 : b.toNat + 24880 ≤ (hs.stk (hs.setTop x' (b + 24880#64))).lim.toNat := by rw [hs.stk_setTop]; show _ ≤ (hs.stk x').lim.toNat; rw [k3]; exact hle
    rw [gvS_store] at h5
    refine wpS_conseq ?_ (hret s' v σ' (hs.setTop x' (b + 24880#64)) φ' h1 h2 h5 h6
      ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, room_take hs hb k2 h3, KGeom.trans w.geom k1, by rw [tkS_store]; exact w.ext.trans h5, Nat.le_trans h6 w.fuel, ?_,
        by show NoteOK wm _ g'.w.nt _ _ _; rw [hnt]; exact NoteOK.zero⟩)
    · intro m hm
      refine Satisfies.mono ?_ hm
      rw [key (hs.setTop x' (b + 24880#64)) φ' k5 k6 { g' with σ := tkS σ', x := hs.setTop x' (b + 24880#64), φ := φ' } rfl rfl rfl, ← k4]
      exact entails_refl _
    · show KPadsKept g.σ.store (tkS σ').store g.x.img (hs.setTop x' (b + 24880#64)).img
      rw [tkS_store]
      exact KPadsKept.trans w.ext h5 w.pads (by have := h7; rw [gvS_store] at this; exact this)
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb (any_absorb hm'))))

end ConLecheX86.F2.Prove.Head
