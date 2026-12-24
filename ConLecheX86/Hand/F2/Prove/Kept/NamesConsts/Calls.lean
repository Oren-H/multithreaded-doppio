import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuQ wpS_callU tOff tWords uidx)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK resWalkXB)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid SetRuns wpS_callSet wpS_call_runs)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

omit [XHost] in
theorem sub8_toNat {p : BitVec 64} {lo : Nat} (h : lo + 8 ≤ p.toNat) : (p - 8#64).toNat = p.toNat - 8 := by
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The slot of a call's return address, cut from the top of the stack area. -/
theorem ncells_push {x : NArgs} {B S : BitVec 64} {v : NSt} {p : BitVec 64} (h : x.r.lo.toNat + 8 ≤ p.toNat) :
    NCells B S x v p = (memRegion (p - 8#64) 8 ∗ NCells B S x v (p - 8#64)) := by
  have e : memRegion x.r.lo (p.toNat - x.r.lo.toNat) = (memRegion (p - 8#64) 8 ∗ memRegion x.r.lo ((p - 8#64).toNat - x.r.lo.toNat)) := by
    rw [memRegion_split_below (n := 8) (by lia), sub8_toNat h]
  unfold NCells rwCells
  rw [e]
  generalize X86WP.Heap.pointsToWords32 B v.us = A
  generalize ((S + 56#64) ↦₆₄ x.r.lim) = L
  generalize ((S + 704#64) ↦₆₄ x.r.lit) = C
  generalize memRegion (p - 8#64) 8 = M8
  generalize memRegion x.r.lo ((p - 8#64).toNat - x.r.lo.toNat) = M
  generalize RCells x.R v.D v.dw v.ws = T
  ac_rfl

/-- What stands at a call: the machine's `s`, the state `v` of the walk, the child `c`. -/
structure AtCall (x : NArgs) (v : NSt) (c : Handle) (s : MachineData) : Prop where
  fix : Fix x s.regs.r14.toBitVec s.regs.r15.toBitVec
  good : Good x v
  rbx : s.regs.rbx.toBitVec = x.R
  rdi : s.regs.rdi.toBitVec.toNat = c
  area : StackArea x.r.lo (s.regs.rsp.toBitVec - 8#64)
  room : x.r.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat
  al : s.regs.rsp.toBitVec.toNat % 16 = 0
  df : s.df = false

/-- What stands at a call of the joint walk's own routines: room for `names_consts_child`, which has no guard. -/
structure AtWalk (x : NArgs) (v : NSt) (c : Handle) (s : MachineData) : Prop extends AtCall x v c s where
  deep : x.r.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat

theorem AtCall.wr {x : NArgs} {v : NSt} {c : Handle} {s : MachineData} (h : AtCall x v c s) : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
  have h1 := h.room
  have h2 : x.r.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by rw [sub8_toNat (lo := x.r.lo.toNat) (by lia)]; lia
  have h3 := (h.area.guard (slack := 0) h2).2
  rwa [BitVec.sub_zero] at h3

/-- **`res_walk_set` for a child that is not resolved.** -/
theorem wpS_nset (hset : ∀ n, SetRuns n) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {x : NArgs} {v : NSt} {c : Handle} (hc : AtCall x v c s) (hdc : (x.r.st.decodeE c).isSome = true) (hnc : v.vis.contains c = false) (hrax : s.regs.rax.toBitVec = 1#64)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "res_walk_set").toBitVec)
    (hmem : P ⊢ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v s.regs.rsp.toBitVec ∗ F)
    (hyes : ∀ (s' : MachineData) (v' : NSt), Kid x.r c v.vis = some (true, v'.vis) → Good x v' → v'.D = v.D → v'.dw = v.dw → v'.ws = v.ws → s'.regs.rax.toBitVec = 1#64 →
      wpS rest Q E (afterCall s s') (Satisfies (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F)))
    (hno : ∀ (s' : MachineData) (v' : NSt), Kid x.r c v.vis = some (false, v'.vis) → Good x v' → Kraken.X64.SysV.SavedRegs s s' → s'.df = false → s'.regs.rdx = s.regs.rdx →
      s'.dmem ⊨ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F → E (Kraken.Labels.label! "res_walk_set__no") s')
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" → (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hroom := hc.room
  have hsub := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by lia)
  have hG := hc.good
  have hback : ∀ (vis' : HSet) (us' : List (BitVec 32)), memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec (x.at v c).r us'
      (s.regs.rsp.toBitVec - 8#64) ∗ (RCells x.R v.D v.dw v.ws ∗ F)) ⊢ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x { v with vis := vis', us := us' } s.regs.rsp.toBitVec ∗ F := by
    intro vis' us'
    rw [ncells_push (x := x) (v := { v with vis := vis', us := us' }) (by lia)]
    unfold NCells
    show _ ⊢ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec (x.at v c).r us' (s.regs.rsp.toBitVec - 8#64) ∗ RCells x.R v.D v.dw v.ws)) ∗ F
    exact Entails.of_eq (by simp only [sepConj_assoc])
  have hst : ∀ (vis' : HSet) (us' : List (BitVec 32)), ArenaOK2 { x.r.st with res := vis' } us' → FreshW x.r.st v.us us' → Good x { v with vis := vis', us := us' } := fun vis' us' h1 h2 =>
    ⟨h1, hG.fr.trans h2, hG.grow, hG.dict, hG.len, hG.inv⟩
  refine wpS_callSet (hset (2 ^ 64)) (x.at v c).r (F := RCells x.R v.D v.dw v.ws ∗ F) htgt ?_ hc.al hc.df hrax ?_ hnc ?_ hc.wr ?_ ?_ ?_
  · refine entails_trans hmem ?_
    rw [ncells_push (x := x) (v := v) (by lia)]
    unfold NCells
    show (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec (x.at v c).r v.us (s.regs.rsp.toBitVec - 8#64) ∗ RCells x.R v.D v.dw v.ws)) ∗ F ⊢ _
    exact Entails.of_eq (by simp only [sepConj_assoc]; rfl)
  · refine ⟨hc.rdi, hc.fix.wf, hG.ar, NameOK.fresh hc.fix.name hG.fr hc.fix.wf, hc.fix.l0, hc.fix.l1, hdc, ?_, ?_⟩
    · show x.r.lo.toNat + 16 ≤ x.r.lim.toNat
      have := hc.fix.lim; lia
    · exact (callEntry s 0).regs.rsp.toBitVec.isLt
  · refine ⟨?_, hc.fix.rdS, ?_, hc.fix.kw⟩
    · show RdOK s.regs.r15.toBitVec (4 * v.us.length)
      rw [hG.fr.1]; exact hc.fix.wrB
    · show StackArea x.r.lo (callEntry s 0).regs.rsp.toBitVec
      rw [callEntry_rsp]; exact hc.area
  · intro s' vis' us' h1 h2 h3 _ hax
    exact X86WP.wpS_conseq (fun m hm => Satisfies.mono (hback vis' us') hm) (hyes s' { v with vis := vis', us := us' } h1 (hst vis' us' h2 h3) rfl rfl rfl hax)
  · intro s' vis' us' h1 h2 h3 hsv hdf' hdx hm
    exact hno s' { v with vis := vis', us := us' } h1 (hst vis' us' h2 h3) hsv hdf' hdx (Satisfies.mono (hback vis' us') hm)
  · intro ra a' s' hg ha hm
    refine hend ra a' s' hg ha ?_
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The arena with another set of marks is a well-formed store. -/
theorem wf2_marks {st : Store} (hwf : st.WF2) (r : HSet) : ({ st with res := r } : Store).WF2 :=
  ⟨hwf.top_two, hwf.top_le, hwf.cap_le, hwf.span, hwf.apart, hwf.parity,
    fun h ent he => ConLecheX86.Link.decodes_ext (st := st) (st' := { st with res := r }) ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩ (hwf.decodes h ent he), hwf.fits, hwf.hdr, hwf.index⟩

/-- **`lpu_go`, `lpu_go_m` for a child whose constants are not asked here**: a level, a list of levels, a resolved node. -/
theorem wpS_nlp {Rq : UArgs → MachineData → Prop} {f : Int64} (hlp : (lpuQ Rq).Meets 0 f) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {x : NArgs} {v : NSt} {c : Handle} (hc : AtCall x v c s)
    (hk : ∃ w, x.r.st.node? c = some w ∧ ConLecheX86.Prove.F9.Lp.LpKind w) (hq : Rq (x.lp s.regs.r14.toBitVec s.regs.r15.toBitVec v c) (callEntry s 0).noMem)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr f.toBitVec)
    (hmem : P ⊢ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v s.regs.rsp.toBitVec ∗ F)
    (hret : ∀ (s' : MachineData) (v' : NSt), Good x v' → v'.vis = v.vis → v.D <+: v'.D → Claim v'.D (x.U c) s'.regs.rax.toBitVec →
      wpS rest Q E (afterCall s s') (Satisfies (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" → (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hroom := hc.room
  have hG := hc.good
  have hcell : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)), NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x { v with D := D, dw := dw, ws := ws } s.regs.rsp.toBitVec ∗ F =
      UCells (x.lp s.regs.r14.toBitVec s.regs.r15.toBitVec v c) D dw ws s.regs.rsp.toBitVec ∗ (((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.r.lit) ∗ F) := by
    intro D dw ws
    rw [ncells_lp (c := c), sepConj_assoc]
  refine wpS_callU (F := ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.r.lit) ∗ F) htgt hlp (x.lp s.regs.r14.toBitVec s.regs.r15.toBitVec v c) ?_ ?_ hq ?_ ?_ hc.fix.wrR hc.fix.wrT ?_ hc.area hc.al hc.df ?_ ?_
  · refine entails_trans hmem ?_
    rw [← hcell]
    exact entails_refl _
  · obtain ⟨w, hw, hkw⟩ := hk
    exact ⟨rfl, rfl, hc.rbx, hc.rdi, wf2_marks hc.fix.wf v.vis, hG.ar, ⟨w, hw, hkw⟩, hc.fix.used, hG.inv, hG.dict, hG.len, (by have := hc.fix.lim; show x.r.lo.toNat + 32 ≤ x.r.lim.toNat; lia), hc.fix.rtop⟩
  · show RdOK s.regs.r15.toBitVec (4 * v.us.length)
    rw [hG.fr.1]; exact hc.fix.wrB
  · exact hc.fix.rdS.sub 56 8 (by decide)
  · show x.r.lo.toNat + 8 ≤ _
    lia
  · intro s' D' dw' ws' hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    have h := hret s' { v with D := D', dw := dw', ws := ws' } ⟨hG.ar, hG.fr, hG.grow.trans h1, h2, h3, h4⟩ rfl h1 h5
    rw [hcell] at h
    exact h
  · intro ra a' s' hg ha hm
    refine hend ra a' s' hg ha ?_
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **A call of the joint walk's own routines**: `hrun` is what is known of every run from the label `f`. -/
theorem wpS_nown {f : Int64} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {x : NArgs} {v : NSt} {c : Handle} (hrun : ∀ (ra : Int64) (t : MachineData), NPre (x.at v c) F ra t → Runs f t (NOut (x.at v c) F ra t))
    (hc : AtWalk x v c s) (hdc : (x.r.st.decodeE c).isSome = true)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr f.toBitVec)
    (hmem : P ⊢ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v s.regs.rsp.toBitVec ∗ F)
    (hyes : ∀ (s' : MachineData) (v' : NSt), Kid x.r c v.vis = some (true, v'.vis) → Good x v' → v.D <+: v'.D → Claim v'.D (x.U c) s'.regs.rax.toBitVec →
      wpS rest Q E (afterCall s s') (Satisfies (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F)))
    (hno : ∀ (a' : Int64) (s' : MachineData) (v' : NSt), AtMissing s.regs.r13.toBitVec ⟨s', a'⟩ → Kid x.r c v.vis = some (false, v'.vis) → Good x v' → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.dmem ⊨ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F → E a' s')
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" → (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hroom := hc.deep
  have hsub := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by lia)
  have hget : s.regs.get64 .rsp - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have hback0 : ∀ v' : NSt, memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec (x.at v c) v' (s.regs.rsp.toBitVec - 8#64) ∗ F) ⊢
      NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F := by
    intro v'
    rw [ncells_push (x := x) (v := v') (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc]
    exact entails_refl _
  have hback : ∀ (ra : Int64) (v' : NSt), ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ ra.toBitVec) ∗ (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec (x.at v c) v' (s.regs.rsp.toBitVec - 8#64) ∗ F) ⊢
      NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F := fun ra v' => entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) (hback0 v')
  refine wpS_call_runs (a := f.toBitVec) (T := fun ra st => ∃ m, NOut (x.at v c) F ra (callEntry { s with dmem := m } ra) st) htgt ?_ hc.wr ?_ ?_
  · intro m hm
    refine ⟨_, sat_split_region (F := NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v (s.regs.rsp.toBitVec - 8#64) ∗ F) (by decide) ?_⟩
    have h := Satisfies.mono hmem hm
    rw [ncells_push (x := x) (v := v) (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc] at h
    exact h
  · intro m hm ra
    rw [Int64.ofBitVec_toBitVec]
    have hm0 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0) 0 ∗
        (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v (s.regs.rsp.toBitVec - 8#64) ∗ F) := by
      rw [memRegion_zero, emp_sepConj]
      have h := Satisfies.mono hmem hm
      rw [ncells_push (x := x) (v := v) (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc] at h
      exact h
    have hcall := callEntry_call (s := { s with dmem := m }) (ra := ra) (d := 0) (sysv_ret_mem (by decide) hm0) hc.al hc.df
    have hh := sysv_call_heap (by decide) hcall
    rw [memRegion_zero, emp_sepConj] at hh
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    refine Runs.mono (hrun ra (callEntry { s with dmem := m } ra) ⟨hc.fix.at hc.good c, hc.good.at c, hc.rbx, hc.rdi, hdc, ?_, ?_, hcall.1, hc.df, ?_⟩) fun st h => ⟨m, h⟩
    · rw [e]; exact hc.area
    · rw [e, hsub]
      show x.r.lo.toNat + 48 ≤ _
      lia
    · rw [e] at hh ⊢
      exact hh
  · intro ra st hst
    obtain ⟨m, hst⟩ := hst
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rcases hst with ⟨hpc, hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf', v', hcl, h1, h2, h3⟩ | ⟨hat, hsv, hdf', v', h1, h2, h3⟩ | ⟨hg, hpc, hany⟩
    · refine .inl ⟨hpc, ?_⟩
      have hsp' : st.data.regs.rsp = s.regs.rsp := by
        apply UInt64.toBitVec_inj.mp
        rw [hsp, e]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hst' : { afterCall s st.data with dmem := st.data.dmem } = st.data := by
        obtain ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ := st
        cases regs
        simp only [callEntry, Reg64s.set64] at hbx hbp h12 h13 h14 h15 hdf' hsp'
        simp only [afterCall, hbx, hbp, h12, h13, h14, h15, hdf', hsp']
      rw [e] at h3
      have h := hyes st.data v' h1 (hc.good.trans h2) h2.grow hcl st.data.dmem (Satisfies.mono (hback0 v') h3)
      rwa [hst'] at h
    · refine .inr ?_
      rw [e] at h3
      exact hno st.pc st.data v' hat h1 (hc.good.trans h2) hsv hdf' (Satisfies.mono (hback ra v') h3)
    · exact .inr (hend ra st.pc st.data hg hpc hany)

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
