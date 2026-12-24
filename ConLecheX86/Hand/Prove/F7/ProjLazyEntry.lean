import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.WcR4Aux
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## The frame -/

/-- One 8-byte cell taken off the top of the stack area. -/
theorem en_step8 {lo r : BitVec 64} {k : Nat} (h : lo.toNat + k + 8 ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (k + 8)) 8 ∗
        memRegion lo ((r - BitVec.ofNat 64 (k + 8)).toNat - lo.toNat) := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - BitVec.ofNat 64 (k + 8)).toNat = r.toNat - (k + 8) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (k + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_below (lo := lo) (r := r - BitVec.ofNat 64 k) (n := 8) (by rw [e1]; lia), e3, e1, e2,
    show r.toNat - k - 8 = r.toNat - (k + 8) from by lia]

/-- **The stack area below the entry's `rsp` `r`**: the nine words of the frame (the four pushed registers, the
five words below them) and the area below `r - 72`. -/
theorem en_frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
          (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗
            memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have e0 : memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 0).toNat - lo.toNat) := by
    rw [show r - BitVec.ofNat 64 0 = r by apply BitVec.eq_of_toNat_eq; simp]
  rw [e0, en_step8 (k := 0) (by lia), en_step8 (k := 8) (by lia), en_step8 (k := 16) (by lia),
    en_step8 (k := 24) (by lia), en_step8 (k := 32) (by lia), en_step8 (k := 40) (by lia),
    en_step8 (k := 48) (by lia), en_step8 (k := 56) (by lia), en_step8 (k := 64) (by lia)]

/-- Everything but the caller's frame goes into `anyHeap` (one part). -/
theorem en_any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- Everything but the caller's frame goes into `anyHeap` (the next part). -/
theorem en_any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact en_any_frame hm

/-! ## The model at the entry's three exits -/

section Model

/-- `Red.view` of a live node: the node, the state unchanged. -/
theorem en_view_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) := by
  simp [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- The probe hits: the model answers none. -/
theorem en_mdl_hit {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {v : NodeE} {r : Handle}
    {σ1 : RState} (hv : x.σ.store.viewE? x.a.pe = some v)
    (hav : (∃ f1 a1, v = .app f1 a1) ∨ (∃ c us, v = .const c us))
    (hp : probeU x.fe x.e .whnf x.a.pe x.σ = .ok (some r, σ1)) :
    Mdl W K L f x x.σ = .ok (none, σ1) := by
  unfold Mdl projLazyOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (en_view_run hv)]
  rcases hav with ⟨f1, a1, rfl⟩ | ⟨c, us, rfl⟩
  · dsimp only
    rw [ConLecheX86.Prove.F7.RM.bind_ok hp]
    rfl
  · dsimp only
    rw [ConLecheX86.Prove.F7.RM.bind_ok hp]
    rfl

/-- `pe` an application, the probe missed: the model goes on with its spine count and head. -/
theorem en_mdl_app {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {f1 a1 : Handle}
    (hv : x.σ.store.viewE? x.a.pe = some (.app f1 a1))
    (hp : probeU x.fe x.e .whnf x.a.pe x.σ = .ok (none, x.σ)) :
    Mdl W K L f x x.σ = (do
      let na ← Red.numArgs x.a.pe
      let h ← Red.appFn x.a.pe
      projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH x.fe) x.fe x.e x.a.sn x.a.i x.a.pe h na) x.σ := by
  unfold Mdl projLazyOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (en_view_run hv)]
  dsimp only
  rw [ConLecheX86.Prove.F7.RM.bind_ok hp]

/-- `pe` neither an application nor a constant: the model answers none. -/
theorem en_mdl_none {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {v : NodeE}
    (hv : x.σ.store.viewE? x.a.pe = some v) (hna : ∀ a b, v ≠ .app a b) (hnc : ∀ c us, v ≠ .const c us) :
    Mdl W K L f x x.σ = .ok (none, x.σ) := by
  unfold Mdl projLazyOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (en_view_run hv)]
  cases v with
  | app a b => exact absurd rfl (hna a b)
  | const c us => exact absurd rfl (hnc c us)
  | _ => rfl

/-- `pe` a constant, the probe missed: the model is `plDef` at the head `pe` with no arguments. -/
theorem en_mdl_const {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {c us : Nat}
    (hv : x.σ.store.viewE? x.a.pe = some (.const c us))
    (hp : probeU x.fe x.e .whnf x.a.pe x.σ = .ok (none, x.σ)) :
    Mdl W K L f x x.σ = plDef L x.fe x.e x.a.sn x.a.i x.a.pe x.a.pe c us 0 x.σ := by
  unfold Mdl projLazyOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (en_view_run hv)]
  dsimp only
  rw [ConLecheX86.Prove.F7.RM.bind_ok hp]
  show projLazyAtOHF2 L (ConLecheX86.F2.Prove.F7.InstLr.lrH x.fe) x.fe x.e x.a.sn x.a.i x.a.pe x.a.pe 0 x.σ = _
  unfold projLazyAtOHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (en_view_run hv)]
  dsimp only
  rw [ConLecheX86.Prove.F7.RM.bind_ok (m := M3c.levelsNilQH us) rfl,
    ite_eq_right (fun h => absurd h.1 (by decide)),
    ConLecheX86.Prove.F7.RM.bind_ok (m := M3c.levelsNilQH us) rfl,
    ite_eq_right (fun h => absurd h.1 (by decide))]
  rfl

/-- A rest whose run from the call's state is the model's run is tied. -/
theorem en_tie {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {rest : RM (Option Handle)}
    (h : Mdl W K L f x x.σ = rest x.σ) : Tie W K L f x rest x.σ :=
  fun _ _ h2 => h.trans h2

end Model

/-! ## Store facts at the tag test, the probe's answer -/

/-- The low half of a word that stands for a number below `2^32` is zero only for zero. -/
theorem en_low32_eq0 {v : BitVec 64} {r : Nat} (h : v.toNat = r) (hr : r < 2 ^ 32)
    (h0 : BitVec.setWidth 32 v = 0#32) : r = 0 := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  lia

/-- A word zero has a zero low half. -/
theorem en_low32_ne0 {v : BitVec 64} (h : v.toNat = 0) (h0 : (BitVec.setWidth 32 v == 0#32) = false) : False := by
  have hv := @id (v = 0#64) (BitVec.eq_of_toNat_eq (by simpa using h))
  subst hv
  simp at h0

/-- The tag byte of a node, zero-extended (`movzbl`), is its tag. -/
theorem en_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32))).toNat = tagOf (.e v) :=
  (ConLecheX86.Prove.Store.tag32u img.us h).trans (ConLecheX86.Prove.Store.live_facts2 hok hv).1

/-- The tag byte is `c`. -/
theorem en_tag_is {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat} (hc : c < 2 ^ 32)
    (h8 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e v) = c := by
  rw [← en_tag hok hv, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The tag byte is not `c`. -/
theorem en_tag_not {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) {c : Nat} (hc : c < 2 ^ 32)
    (h8 : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e v) ≠ c := by
  intro he
  have e : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq
    rw [en_tag hok hv, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [e] at h8
  simp at h8

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
theorem r_entry {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
     :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hal, hargs, hacc⟩ := hpre
  have hargsT : (plC W K L npl f).args x t.noMem := by
    have h := hargs
    simp only [plC, ConLecheX86.F2.Prove.F7.rmC, PL.regs, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have haccT : (plC W K L npl f).acc x t.noMem := by
    have h := hacc
    simp only [plC, ConLecheX86.F2.Prove.F7.rmC, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hregs]; exact hal
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hdn, hlive, -⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have hup := Node.units_pos (Node.e v)
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hacc0.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc0.1.1
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
    TowerCell]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted (by rw [hregs])
      (by rw [hregs]) hdf hkept ?_
    have h' := en_any_frame hm
    repeat replace h' := en_any_absorb h'
    exact h'
  rename_i hg
  have hsl : cStackSlack = 331776 := rfl
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [en_frame9 h72]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.pe := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt hw32,
      Nat.mod_eq_of_lt (Nat.lt_trans hw32 (by decide))]
  have hix' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by
    rw [hix]; lia
  have hbase : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.df = false →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      Base W K L npl f x t (G.ent x) s' := by
    intro s' h1 h2 h3 h4 h5
    refine ⟨?_, h2, Kept.intro, ?_, ?_, ?_, halT, ?_, hargsT, haccT, hrep,
      ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
    · rw [h1, ← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [h3, hregs]
    · rw [h4, hregs]
    · rw [h5, hix]
    · rw [← hsp]; exact hge
  have hmem : ∀ m : DataMem, m ⊨ ((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rdx.toBitVec ∗
        (s.regs.rsp.toBitVec - 64#64) ↦₆₄ s.regs.rsi.toBitVec ∗
          (s.regs.rsp.toBitVec - 72#64) ↦₆₄ s.regs.rcx.toBitVec ∗
            (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
              (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                  (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                    s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                      ((ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) s.regs.r14.toBitVec
                            s.regs.r15.toBitVec x.x ∗
                          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
                              (s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ ∗
                                (s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
                            memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                              memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
                                memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗
                        R)) →
      m ⊨ Mem W x R ra t x.x x.φ none (s.regs.rsp.toBitVec - 72#64) := by
    intro m hm
    have e1 : s.regs.rsp.toBitVec - 72#64 + 72#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 72#64 + 64#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec - 72#64 + 56#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec - 72#64 + 48#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : s.regs.rsp.toBitVec - 72#64 + 40#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e6 : s.regs.rsp.toBitVec - 72#64 + 32#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e7 : s.regs.rsp.toBitVec - 72#64 + 24#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e8 : s.regs.rsp.toBitVec - 72#64 + 16#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e9 : s.regs.rsp.toBitVec - 72#64 + 8#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    simp only [Mem, Fr, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, ← h14, ← h15, ← hregs]
    xsep hm
  xrun hk
  ·
    rename_i ht5
    rw [hix] at ht5
    have h5 := en_tag_is hok hv (c := 5) (by decide) ht5
    obtain ⟨f1, a1, rfl⟩ : ∃ f1 a1, v = .app f1 a1 := by
      cases v <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩
    xcut .probe
    · exact ⟨hbase _ rfl hdf rfl rfl rfl, Or.inl ⟨f1, a1, hv⟩⟩
    · exact hmem _ hm
  ·
    rename_i ht5 ht4
    rw [hix] at ht5 ht4
    have h5 := en_tag_not hok hv (c := 5) (by decide) ht5
    have h4 := en_tag_not hok hv (c := 4) (by decide) ht4
    xcut .none_ (G.ent x)
    · refine ⟨hbase _ rfl hdf rfl rfl rfl, en_mdl_none W K L hv ?_ ?_⟩
      · rintro a b rfl; exact h5 rfl
      · rintro a b rfl; exact h4 rfl
    · exact hmem _ hm
  ·
    rename_i _ ht4
    rw [hix] at ht4
    have h4 := en_tag_is hok hv (c := 4) (by decide) ht4
    obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by
      cases v <;> simp [tagOf] at h4 <;> exact ⟨_, _, rfl⟩
    xcut .probe
    · exact ⟨hbase _ rfl hdf rfl rfl rfl, Or.inr ⟨c, us, hv⟩⟩
    · exact hmem _ hm

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__probe`**: the probe `kr_x_get(pe, 0)` of the whnf slot. A hit reaches
`proj_lazy__none`; on a miss an application reaches `proj_lazy__app` and a constant `proj_lazy__def` with no
arguments, at the entry's model state (the probe reads only) and the call's image and fuel. -/
theorem r_probe {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {ng : Nat} (hng : ng + 128 ≤ cStackSlack)
    (hG : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h => probeU fe e .whnf h) ng).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) .probe := by
  xenter hk
  obtain ⟨hbase, hpv⟩ := hpre
  obtain ⟨v, hv, hav⟩ : ∃ v, x.σ.store.viewE? x.a.pe = some v ∧
      ((∃ f1 a1, v = .app f1 a1) ∨ (∃ c us, v = .const c us)) := by
    rcases hpv with ⟨f1, a1, hv⟩ | ⟨c, us, hv⟩
    · exact ⟨_, hv, Or.inl ⟨f1, a1, rfl⟩⟩
    · exact ⟨_, hv, Or.inr ⟨c, us, rfl⟩⟩
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep, hgeo, hext, hφ1, hpk⟩ := hbase
  simp only [G.ent] at hrep hgeo hext hφ1 hpk
  have hargs0 := hargsT
  have hacc00 := haccT
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hlive, -⟩, -, hφn, hφt, hlo, hneed⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc00
  have hok := hrep.1
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hsl := @id (cStackSlack = 331776) rfl
  have htN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add] at h1
    have h2 := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_ofNat] at h1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 80) (by show x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat; lia)
    have e : t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = _
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e] at h1; exact h1
  have hpe32 := @id (x.a.pe < 2 ^ 32) (ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlive)
  xrun hk
  refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (F := Fr ra t s.regs.rsp.toBitVec none ∗ R) (by xtgt) hG
    (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, x.a.pe⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle)
    ?hmem hS hB ?hregs hrep (by show x.φ ≤ fuelTop; lia) (by show x.φ ≤ fuelTop; lia) hlo
    (by show x.lo.toNat + ng + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) hacc0 trivial hareaC hal0
    (by first | rfl | exact hdf) ?hret ?hend
  case hmem =>
    simp only [Mem, ConLecheX86.F2.Prove.F7.KAt] at hmem ⊢
    xent
  case hregs =>
    refine ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32, by first | rfl | decide | simp, hlive⟩
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg h14 h15
      hkept (en_any_absorb hm')))
  case hret =>
    intro s3 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    have hm1' := @id (probeU x.fe x.e .whnf x.a.pe x.σ = .ok (v1, σ1)) hm1
    have hσ1 : σ1 = x.σ := ConLecheX86.Prove.F7.WhnfCore.probeU_state hm1'
    subst hσ1
    have hφ1x : φ1 ≤ x.φ := hφ1'
    have hok1 := hrep1.1
    have hbase1 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = false → s'.regs.r14 = s.regs.r14 →
        s'.regs.r15 = s.regs.r15 → s'.regs.rbx = s.regs.rbx → Base W K L npl f x t ⟨x1, x.σ, φ1⟩ s' := by
      intro s' e1 e2 e3 e4 e5
      refine ⟨?_, e2, hkept, ?_, ?_, ?_, hal, hlimt, hargsT, haccT, hrep1, hgeo1, hext1, hφ1x, hext1_pk⟩
      · show s'.regs.rsp.toBitVec + 72#64 = _
        rw [e1]; exact hsp
      · rw [e3]; exact h14
      · rw [e4]; exact h15
      · rw [e5]; exact hbx
    have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hacc1.1.2.1
    obtain ⟨-, -, -, hend1, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok1 hv
    have hpu := Node.units_pos (Node.e v)
    have hbxl : s.regs.rbx.toBitVec.toNat < x1.img.us.length := by rw [hbx]; lia
    simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hB]
    cases v1 with
    | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      obtain ⟨wr, hwr⟩ := Option.isSome_iff_exists.mp hr2
      obtain ⟨-, -, hr2', -, hr32⟩ := ConLecheX86.Prove.Store.live_facts2 hok1 hwr
      have hmdl := en_mdl_hit W K L (f := f) hv hav hm1'
      xrun hk
      · xcut (.none_ ⟨x1, x.σ, φ1⟩)
        · exact ⟨hbase1 _ rfl (by first | rfl | exact hdf) rfl rfl rfl, hmdl⟩
        · show m ⊨ Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec
          refine Satisfies.mono ?_ hm
          simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← hB]
          xent
      all_goals
        exfalso
        have hr1' := @id (s3.regs.rax.toBitVec.toNat = r) hr1
        have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
        have := en_low32_eq0 hr1' hr32 hz
        lia
    | none =>
      have hr0 := @id ((afterCall _ s3).noMem.regs.rax.toBitVec.toNat = 0) hres1
      rcases hav with ⟨f1, a1, rfl⟩ | ⟨c, us, rfl⟩
      ·
        xrun hk
        · exfalso; rename_i hz; exact en_low32_ne0 hres1 hz
        · xcut (.app x1 φ1)
          · exact ⟨hbase1 _ rfl (by first | rfl | exact hdf) rfl rfl rfl, ⟨f1, a1, hv⟩, en_tie W K L (en_mdl_app W K L hv hm1')⟩
          · show m ⊨ Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec
            refine Satisfies.mono ?_ hm
            simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            rw [← hB]
            xent
        · exfalso
          have ht5 : (BitVec.setWidth 8 (x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 5#8) = false := by
            assumption
          rw [hbx] at ht5
          have h5 := ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok1.arena hv ht5
          exact h5 rfl
      ·
        xrun hk
        · exfalso; rename_i hz; exact en_low32_ne0 hres1 hz
        · exfalso
          have ht5 : BitVec.setWidth 8 (x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
          rw [hbx] at ht5
          have h5 := ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok1.arena hv ht5
          exact absurd h5 (by first | simp [tagOf] | (intro h; simp [tagOf] at h))
        · xcut (.dfn x1 φ1 x.a.pe c us 0)
          · refine ⟨hbase1 _ rfl (by first | rfl | exact hdf) rfl rfl rfl, ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32, rfl, hv, ?_, ?_⟩,
              en_tie W K L (en_mdl_const W K L hv hm1')⟩
            · rw [Red.appFnS, hv]
            · rw [Red.numArgsS, hv]
          · show m ⊨ Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec
            refine Satisfies.mono ?_ hm
            simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            rw [← hB]
            xent

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
