import ConLecheX86.F2.Prove.Head.RetR
import ConLecheX86.F2.Prove.Head.RoomR
import ConLecheX86.Prove.Kept.Tail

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
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts end_any)

/-! ## The room at the area's bottom -/

section

variable [XHost] {W : KView} (hs : W.Stk)

/-- **The cells at the area's bottom.** -/
theorem roomA_cells {S B b : BitVec 64} {x : KImg (KView.withEnv W)} (hb : b.toNat + 24880 < 2 ^ 64) (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat) :
    (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ b) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗
      memRegion (b + 24880#64) ((hs.stk x).lim.toNat - (b + 24880#64).toNat)) ∗ memRegion b 24880 =
      KCells (KView.withEnv W) S B (hs.setTop x b) := by
  have hl := (hs.stk x).lim.isLt
  have e : memRegion b ((hs.stk x).lim.toNat - b.toNat) =
      memRegion b 24880 ∗ memRegion (b + 24880#64) ((hs.stk x).lim.toNat - (b + 24880#64).toNat) := by
    rw [at24880 hb, show (hs.stk x).lim.toNat - b.toNat = 24880 + ((hs.stk x).lim.toNat - (b.toNat + 24880)) by lia,
      memRegion_split b 24880 ((hs.stk x).lim.toNat - (b.toNat + 24880)) (by lia)]
  rw [hs.kcells_raised, e]
  ac_rfl

/-- **The state's word of the room**: given back whole. -/
theorem roomA_give {fe : EnvV} {b : BitVec 64} {x : KImg (KView.withEnv W)} {σ : RState} (hb : b.toNat + 24880 < 2 ^ 64) (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat)
    (htop : (hs.stk x).top = b + 24880#64) (h : KRep (KView.withEnv W) fe x σ) : KRep (KView.withEnv W) fe (hs.setTop x b) (gaS σ) := by
  have h1 := hs.krep_setTop b h
  have h2 := hs.krep_room h
  have e : gaS σ = { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - b.toNat } } := by
    unfold gaS
    rw [h2, areaBytes_eq, htop, at24880 hb, show (hs.stk x).lim.toNat - (b.toNat + 24880) + 24880 = (hs.stk x).lim.toNat - b.toNat by lia]
  rw [e]; exact h1

/-- **The state's word of the room**: taken again. -/
theorem roomA_take {fe : EnvV} {b : BitVec 64} {x : KImg (KView.withEnv W)} {σ : RState} (hb : b.toNat + 24880 < 2 ^ 64)
    (htop : (hs.stk x).top = b) (h : KRep (KView.withEnv W) fe x σ) : KRep (KView.withEnv W) fe (hs.setTop x (b + 24880#64)) (taS σ) := by
  have h1 := hs.krep_setTop (b + 24880#64) h
  have h2 := hs.krep_room h
  have e : taS σ = { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - (b + 24880#64).toNat } } := by
    unfold taS
    rw [h2, areaBytes_eq, htop, at24880 hb, show (hs.stk x).lim.toNat - b.toNat - 24880 = (hs.stk x).lim.toNat - (b.toNat + 24880) by lia]
  rw [e]; exact h1

/-- **What the image at the area's bottom may access.** -/
theorem roomA_acc {S B b : BitVec 64} {x : KImg (KView.withEnv W)} (hacc : AreaAcc b) (hlow : 266240 ≤ b.toNat) (h8 : b.toNat % 8 = 0)
    (hle : b.toNat + 24880 ≤ (hs.stk x).lim.toNat) (htop : (hs.stk x).top = b + 24880#64) (h : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setTop x b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, k2, -, -, k5⟩ := hs.acc h5
  have k2 : WrOK (hs.stk x).top ((hs.stk x).lim.toNat - (hs.stk x).top.toNat) := k2
  have hb := hacc.2
  refine ⟨h1, h2, h3, h4, hs.acc_set h5 ⟨?_, ?_, hlow, h8, k5⟩⟩
  · show b.toNat ≤ (hs.stk x).lim.toNat
    lia
  · show WrOK b ((hs.stk x).lim.toNat - b.toNat)
    rw [show (hs.stk x).lim.toNat - b.toNat = 24880 + ((hs.stk x).lim.toNat - (b.toNat + 24880)) by lia]
    refine wrOK_two hacc.1 ?_
    rw [htop, at24880 hb] at k2
    exact k2

/-- **Behind the callee.** `x'`: the image that it leaves; at the old top it is as a call from `x` leaves it, and `x'` is that image at the area's bottom. -/
theorem roomA_back {b : BitVec 64} {x x' : KImg (KView.withEnv W)} (htop : (hs.stk x).top = b + 24880#64)
    (h : KGeom (KView.withEnv W) (hs.setTop x b) x') :
    KGeom (KView.withEnv W) x (hs.setTop x' (b + 24880#64)) ∧ (hs.stk x').top = b ∧ x' = hs.setTop (hs.setTop x' (b + 24880#64)) b := by
  obtain ⟨h1, h2⟩ := hs.kgeom_setTop h
  rw [htop] at h1
  have h3 : (hs.stk x').top = b := by rw [h2]
  refine ⟨h1, h3, ?_⟩
  rw [hs.setTop_setTop]
  conv => rhs; rw [← h3]
  rw [hs.setTop_self]

end

/-! ## The jump -/

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

/-- A table with one cut at `wm_run__core_end`. -/
def endCuts (P : MachineData → Prop) (Q : DataMem → Prop) : Cuts Unit where
  lab := fun _ => "wm_run__core_end"
  pre := fun _ => P
  mem := fun _ _ => Q
  meas := fun _ _ => 1

/-- The end of a call of a knot contract, opened: a return with its values, what holds of them and the memory, or an exit. -/
theorem rmC_out {V : KView} {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {k : Nat} {a : KArgs V α} {F : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (rmC V sig m k).Outcome 0 a F ra t st) :
    (st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ st.data.df = false ∧ Kraken.X64.SysV.SavedRegs t st.data ∧
      ∃ v σ' x' φ', (m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' st.data.noMem ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧
        KPadsKept a.σ.store σ'.store a.x.img x'.img) ∧
        (st.data.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) ∨
      (ConLecheX86.Prove.Exit.GiveUpAt t.noMem st.pc st.data.noMem ∧ (st.data.dmem ⊨ anyHeap ∗ F)) := by
  rcases h with ⟨hpc, ⟨k1, k2, k3, k4⟩, -, -⟩ | h
  · refine Or.inl ⟨hpc, k1, k2, k3, ?_⟩
    have h1 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) k4)
    rw [memRegion_zero, emp_sepConj] at h1
    obtain ⟨hh, h2, h3⟩ := h1
    simp only [rmC, sepExists_sepConj_left, sepExists_sepConj_right] at h2
    obtain ⟨v, σ', x', φ', h2⟩ := h2
    dsimp only at h2
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at h2
    exact ⟨v, σ', x', φ', h2.1, hh, h2.2, h3⟩
  · exact Or.inr h

set_option maxHeartbeats 8000000 in
/-- **`wm_run__core_end`.** -/
theorem core_end_runs {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hret : ∀ v f σ' x' φ' q, Retd hs y t b M R ra v f σ' x' φ' q → post ⟨q, ra⟩)
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (g : G W) (s0 : MachineData)
    (h : Facts L hs K C wm n y t b M .handT g s0) (hm1' : g.s.mode = 1) (ha : g.s.a = g.s.sb) (hmem0 : s0.dmem ⊨ Mem y R ra t b g) :
    Runs (Kraken.Labels.label! "wm_run__core_end") s0 post := by
  refine (endCuts (fun q => q.regs = s0.regs ∧ q.df = false) (Satisfies (Mem y R ra t b g))).runs_label (fun _ => ?_) () rfl ⟨rfl, h.df⟩ hmem0
  xenter hk
  obtain ⟨rg, z, st, df, dm⟩ := s
  obtain ⟨hr, hd⟩ := hpre
  dsimp only at hr hd
  subst hr; subst hd
  have h14' : s0.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s0.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  have hW : WrOK s0.regs.rbp.toBitVec 24880 := by rw [hbp]; exact h.run.acc.1
  have hwS : WrOK s0.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have hsl : cStackSlack = 331776 := rfl
  have h1 := h.run.slack; have h2 := h.run.lim; have h3 := h.run.al; have h4 := h.run.area
  have h5 := t.regs.rsp.toBitVec.isLt
  obtain ⟨hbx, h13, h12⟩ := id h.head
  have hl : LiveE g.σ.store g.s.t := live_of_dec h.safe.at'.1
  obtain ⟨-, hb3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s0.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; lia
  have hb := h.run.acc.2
  have htop : (hs.stk g.x).top = b + 24880#64 := by rw [hs.stk_geom h.geom]; exact h.run.stk
  have hle : b.toNat + 24880 ≤ (hs.stk g.x).lim.toNat := by
    have h1 := (hs.acc h.acc.2.2.2.2).1
    rw [show hs.get g.x.kept = hs.stk g.x from rfl, htop, at24880 hb] at h1; exact h1
  have et : t.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 40#64 := by rw [h.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hN : s0.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [h.rsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hst : WrOK s0.regs.rsp.toBitVec 48 := h4.2.2.within (by simp only [BitVec.toNat_sub]; lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s0.regs.rsp.toBitVec + 32#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s0.regs.rsp.toBitVec + 24#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s0.regs.rsp.toBitVec + 16#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 = s0.regs.rsp.toBitVec + 8#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ebf := h.safe.wf
  clear hmem
  refine wpS_conseq (M' := Satisfies ((hs.kRest s0.regs.r14.toBitVec y.B g.x ∗ ((s0.regs.r14.toBitVec + 680#64) ↦₆₄ (b + 24880#64)) ∗ ((s0.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk g.x).lim) ∗
      memRegion (b + 24880#64) ((hs.stk g.x).lim.toNat - (b + 24880#64).toNat)) ∗ KnotWords s0.regs.r14.toBitVec y.lim g.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC s0.regs.rbp.toBitVec g.w ∗ AreaB b) ∗ (WFrame ra t ∗ R)))
    (fun _ hm => Satisfies.mono ?_ hm) ?_
  · show Mem y R ra t b g ⊢ _
    rw [Mem, hs.kcells_eq, XStk.cells, htop, h14', hbp]
    exact entails_trans (Q := _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (area_bytes ebf.hp ebf.rc)))))) (entails_refl _)
  simp only [HwC, WFrame, ← h.rsp, e1, e2, e3, e4]
  rw [et]
  xrun hk
  refine fun mm hm => runs_trans ?_ (fun _ hst => Runs.done (Or.inl hst))
  have hrep0 := roomA_give hs hb hle htop h.rep
  have hacc0 := roomA_acc hs h.run.acc h.run.low h.run.al8 hle htop h.acc
  have hl0 : LiveE (gaS g.σ).store g.s.t := by rw [gaS_store]; exact hl
  have hdw : g.w.d.toNat = y.a.d := by rw [h.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
  have hal' : Kraken.X64.Stack.EntryAligned t := h3
  have hsk : StackAt 0 t.regs.rsp.toBitVec := h4.guard (by lia)
  have hrg : memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion y.lo (s0.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ memRegion s0.regs.rsp.toBitVec 8 ∗ memRegion (s0.regs.rsp.toBitVec + 8#64) 8 ∗
        memRegion (s0.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec + 24#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec + 32#64) 8 := by
    rw [show t.regs.rsp.toBitVec.toNat - y.lo.toNat = (s0.regs.rsp.toBitVec.toNat - y.lo.toNat) + 40 by lia,
      memRegion_split _ _ 40 (by lia), show y.lo + BitVec.ofNat 64 (s0.regs.rsp.toBitVec.toNat - y.lo.toNat) = s0.regs.rsp.toBitVec by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
    have k0 : memRegion s0.regs.rsp.toBitVec 40 = memRegion s0.regs.rsp.toBitVec 8 ∗ memRegion (s0.regs.rsp.toBitVec + 8#64) 32 := memRegion_split _ 8 32 (by decide)
    have k1 : memRegion (s0.regs.rsp.toBitVec + 8#64) 32 = memRegion (s0.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec + 16#64) 24 :=
      region_step _ 8 24 (by decide)
    have k2 : memRegion (s0.regs.rsp.toBitVec + 16#64) 24 = memRegion (s0.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec + 24#64) 16 :=
      region_step _ 16 16 (by decide)
    have k3 : memRegion (s0.regs.rsp.toBitVec + 24#64) 16 = memRegion (s0.regs.rsp.toBitVec + 24#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec + 32#64) 8 :=
      region_step _ 24 8 (by decide)
    rw [k0, k1, k2, k3]
  have hm1 : mm ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells (KView.withEnv W) y.S y.B (hs.setTop g.x b) ∗ KnotWords y.S y.lim g.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) := by
    rw [hrg, ← roomA_cells hs hb hle, emp_sepConj, ← h14', et]
    have har := bytes_region (b := b) (w := g.w)
    refine SepProp.Satisfies.mono ?_ hm
    rw [hbp]
    simp only [HwC] at har
    refine entails_trans (Q := (_ ∗ AreaB b) ∗ ?G) ?h1 (entails_trans (sepConj_mono_left har) ?h3)
    case h1 => xent
    case h3 => xent
  refine hwc.use (x := (⟨y.S, y.B, y.fe, hs.setTop g.x b, gaS g.σ, g.φ, y.e, y.lo, y.lim, ⟨g.s.t, true, y.a.d⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HFD))
    (R := R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ ?_)
  · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (d := 0) ?_ (by first | rfl | exact h.df) (by decide) ?_
    · show (s0.regs.rsp.toBitVec + 40#64).toNat % 16 = 8
      rw [← et]; exact h3
    · show mm ⊨ ((s0.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) y.S y.B (hs.setTop g.x b) ∗ KnotWords y.S y.lim g.φ y.e ∗ emp ∗ memRegion y.lo ((s0.regs.rsp.toBitVec + 40#64).toNat - y.lo.toNat)) ∗ R)
      rw [memRegion_zero, emp_sepConj, ← et]; exact hm1
  · refine ⟨h14', h15', ⟨?_, rfl, ?_, hl0⟩, hrep0, h.le_n (by decide), Nat.le_trans h.fuel h.run.top, h.run.slack, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s0.regs.rbx.toBitVec)).toNat = g.s.t
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; lia
    · exact hdw
    · show y.lo.toNat + 0 ≤ (s0.regs.rsp.toBitVec + 40#64).toNat
      rw [← et]; lia
  · refine ⟨hacc0, trivial, ?_⟩
    show StackArea y.lo (s0.regs.rsp.toBitVec + 40#64)
    rw [← et]; exact h4
  · show StackAt 0 (s0.regs.rsp.toBitVec + 40#64)
    rw [← et]; exact hsk
  rcases rmC_out hst with ⟨hpc, k1, k2, k3, v, σ2, x2, φ2, ⟨hrun2, hres2, hrep2, hgeo2, hext2, hφ2, hpk2⟩, hm2⟩ | ⟨he, hany⟩
  · obtain ⟨hr2, hlv2⟩ : st.data.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
    obtain ⟨hg3, ht3, hx3⟩ := roomA_back hs htop hgeo2
    have hrep3 := roomA_take hs hb ht3 hrep2
    let g1 : G W := { s := { g.s with t := v }, σ := taS σ2, x := hs.setTop x2 (b + 24880#64), φ := φ2, w := g.w }
    let q1 : MachineData := { s0 with regs := { s0.regs with rax := ⟨BitVec.ofNat 64 v⟩, rdx := ⟨0#64⟩ } }
    have hd : Did L K C wm n y t b .handT g (.ret false) g1 q1 := {
      step := (by
        show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
        rw [runBind (give_none (P := runP K C n y) ha)]
        dsimp only
        rw [ite_eq_left hm1']
        rw [giveAM_bind]
        show ((K y.fe n y.e).whnfCore true y.a.d g.s.t >>= _) (gaS g.σ) = _
        rw [runBind hrun2]
        rfl)
      live := (by show LiveE (taS σ2).store v; rw [taS_store]; exact hlv2)
      paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := h.rbp, rsp := h.rsp, df := h.df, r14 := h.r14, r15 := h.r15
      head := ⟨rfl, rfl⟩
      hw := { h.hw.relab (l' := .ret false) (by decide) (fun e => e) (by decide) (by decide) with }
      note := trivial, rep := hrep3, geom := hg3, ext := (by show g.σ.store.Ext (taS σ2).store; rw [taS_store]; exact (gaS_store g.σ) ▸ hext2)
      fuel := hφ2, pads := (by show KPadsKept g.σ.store (taS σ2).store g.x.img _; rw [taS_store]; exact (gaS_store g.σ) ▸ hpk2) }
    have f1 := (Did.out keeps falls h hd).1
    obtain ⟨A₂, -, heq⟩ := f1.eq
    have hnw : y.a.want = true → False := fun hw => by
      have h1 := h.safe.want hm1'
      rw [show (runP K C n y).want = y.a.want from rfl, hw] at h1; cases h1
    have key := hret v false (taS σ2) (hs.setTop x2 (b + 24880#64)) φ2 st.data
      ⟨heq.trans (wmLoop_retF2 L _ _ _ _), live_of_dec f1.safe.at', f1.rep, f1.geom, f1.ext, f1.fuel, f1.pads, ?_, k2, ?_, ?_, fun hw => (hnw hw).elim, ?_⟩
    · exact hpc ▸ key
    · rw [k1]
      show s0.regs.rsp.toBitVec + 40#64 + 8#64 = _
      rw [← et]
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := k3
      exact ⟨q1, q2, q3, q4, q5.trans h.r14, q6.trans h.r15⟩
    · apply BitVec.eq_of_toNat_eq
      rw [hr2, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (live_facts hrep2.1 hlv2).2.2.2.2 (by decide))).symm
    · rw [← hx3]
      refine SepProp.Satisfies.mono ?_ hm2
      show memRegion (s0.regs.rsp.toBitVec + 40#64) 8 ∗ (KCells (KView.withEnv W) y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗ emp ∗
        memRegion y.lo ((s0.regs.rsp.toBitVec + 40#64).toNat - y.lo.toNat)) ∗ R ⊢ _
      rw [← et]
      xent
  · exact hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans he h.r14 h.r15 Kept.intro) hany

end

end ConLecheX86.F2.Prove.Head
