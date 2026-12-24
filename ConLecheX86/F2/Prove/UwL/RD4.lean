import ConLecheX86.F2.Prove.UwL.RD3
import ConLecheX86.Hand.Prove.F5.InlineLoopsN

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

theorem lcell_region [XHost] (raw : Option Handle) (a : BitVec 64) : LCell raw a ⊢ memRegion a 8 := by
  cases raw with
  | none => exact entails_refl _
  | some c => exact pointsTo64_memRegion _ _

/-- **Mode L's memory given back**: the padding, the buffer and the 80 bytes are stack again. -/
theorem memL_free {g : St (KView.withEnv W)} {args : List Handle} {raw : Option Handle} {b r0 : BitVec 64} (hr : r0.toNat = b.toNat + 80 + bufSz args.length)
    (hlo : x.lo.toNat ≤ b.toNat) (h32 : args.length < 2 ^ 32) :
    MemL x R ra t g args.length (Args args r0) raw r0 b ⊢ MemA x R ra t g r0 := by
  have hge := bufSz_ge args.length
  have hrl := r0.isLt
  have e1 : memRegion x.lo (r0.toNat - x.lo.toNat) = memRegion x.lo (b.toNat - x.lo.toNat) ∗ memRegion b (80 + bufSz args.length) := by
    rw [show r0.toNat - x.lo.toNat = (b.toNat - x.lo.toNat) + (80 + bufSz args.length) by lia, memRegion_split _ _ _ (by lia)]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e2 : memRegion b (80 + bufSz args.length) = memRegion b (bufSz args.length - 4 * args.length) ∗
      (memRegion (r0 - 80#64 - BitVec.ofNat 64 (4 * args.length)) (4 * args.length) ∗ memRegion (r0 - 80#64) 80) := by
    rw [show 80 + bufSz args.length = (bufSz args.length - 4 * args.length) + (4 * args.length + 80) by lia, memRegion_split _ _ _ (by lia),
      memRegion_split _ (4 * args.length) 80 (by lia)]
    congr 2
    · congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : memRegion (r0 - 80#64) 80 = memRegion (r0 - 80#64) 24 ∗ (memRegion (r0 - 56#64) 8 ∗ memRegion (r0 - 48#64) 48) := by
    have h1 := memRegion_split (r0 - 80#64) 24 56 (by decide)
    have h2 := memRegion_split (r0 - 56#64) 8 48 (by decide)
    rw [show r0 - 80#64 + BitVec.ofNat 64 24 = r0 - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
    rw [show r0 - 56#64 + BitVec.ofNat 64 8 = r0 - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
    rw [show (80 : Nat) = 24 + 56 from rfl, h1, show (56 : Nat) = 8 + 48 from rfl, h2]
  have hw : Args args r0 ⊢ memRegion (r0 - 80#64 - BitVec.ofNat 64 (4 * args.length)) (4 * args.length) := by
    have := words32_region (r0 - 80#64 - BitVec.ofNat 64 (4 * args.length)) (args.map (BitVec.ofNat 32)) (by rw [List.length_map]; lia)
    rwa [List.length_map] at this
  unfold MemL MemA Knot
  rw [e1, e2, e3]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono hw
    (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (lcell_region _ _)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-- The frame's top. -/
theorem InL.r0n {k : Nat} {s : MachineData} (h : InL E x t k s) :
    (s.regs.rsp.toBitVec + s.regs.r13.toBitVec).toNat = s.regs.rsp.toBitVec.toNat + 80 + bufSz k := by
  have h1 := h.low; have h2 := h.r13; have h3 := t.regs.rsp.toBitVec.isLt
  simp only [BitVec.toNat_add, h2]; lia

set_option maxHeartbeats 4000000 in
theorem r_insted {k : Nat} (hk : XInfixAt Code.code k) (g : St (KView.withEnv W)) (args : List Handle) (raw : Option Handle) (a : Handle) (i : Nat) :
    Reg W E (.insted g args raw a i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hw, hL, ha, hla, hi1, hik, hax, hbx⟩ := hpre
  have h12 := hL.r12
  have hk32 := hL.k32
  xrun hk
  ·
    have hi : i = args.length := by
      have h : s.regs.rbx.toBitVec = s.regs.r12.toBitVec := by assumption
      rw [← hbx, h, h12]
    subst hi
    xcut (.lamfree g args raw a)
    · exact ⟨(hw.next (mk_end _ _) rfl rfl hw.df), hL.same rfl rfl rfl, ha, hax⟩
    · xsep hm
  · rename_i hb
    have hne : ¬ s.regs.rbx.toBitVec = s.regs.r12.toBitVec := by simpa using hb
    have hi : i < args.length := by
      rcases Nat.lt_or_eq_of_le hik with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hbx, h12, h])) hne
    xcut (.mk g args raw a i)
    · refine ⟨hw.same rfl rfl hw.df, hL.same rfl rfl rfl, ha, hla, hi1, hi, hax, ?_, ?_⟩
      · show s.regs.rbx.toBitVec - s.regs.r12.toBitVec = _
        rw [← hbx, ← h12, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
      · show _ = s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64
        first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · xsep hm
    · show 17 * 2 ^ 40 + (args.length - i) < 18 * 2 ^ 40
      lia

set_option maxHeartbeats 4000000 in
theorem r_lamfree {k : Nat} (hk : XInfixAt Code.code k) (g : St (KView.withEnv W)) (args : List Handle) (raw : Option Handle) (a : Handle) :
    Reg W E (.lamfree g args raw a) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hw, hL, ha, hax⟩ := hpre
  have hroom := hL.room
  xrun hk
  xcut (.tailv g a)
  · refine ⟨hw.same rfl rfl hw.df, ?_, ha, hax⟩
    rw [← hL.top]; exact BitVec.add_comm _ _
  · have h := Satisfies.mono (memL_free hL.r0n (by lia) hL.k32) hm
    rw [BitVec.add_comm] at h
    exact h

set_option maxHeartbeats 4000000 in
theorem r_mk {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (args : List Handle) (raw : Option Handle)
    (a : Handle) (i : Nat) : Reg W E (.mk g args raw a i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hw, hL, ha, hla, hi1, hi, hax, hbx, hbp⟩ := hpre
  obtain ⟨hal, hneed, harea⟩ := hL.stk G (n := 0) (by decide)
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have hr13 := hL.r13
  have hlow := hL.low
  have hk32 := hL.k32
  have htl := t.regs.rsp.toBitVec.isLt
  have hge := bufSz_ge args.length
  have hwf := hw.rep.1.wf
  have hr0 := hL.r0n
  have hal32 : a < 2 ^ 32 := by
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp ha
    exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hva)).2
  have hci : LiveE g.σ.store args[i] := hla _ (List.getElem_mem hi)
  have hci32 : args[i] < 2 ^ 32 := by
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hci
    exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hva)).2
  let A : BitVec 64 := s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64 - BitVec.ofNat 64 (4 * args.length)
  have hAn : A.toNat = s.regs.rsp.toBitVec.toNat + (bufSz args.length - 4 * args.length) := by
    show (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64 - BitVec.ofNat 64 (4 * args.length)).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hr0]
    simp only [BitVec.toNat_ofNat]; lia
  have hbx' : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 (args.length - i) := by
    rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hbxN := ConLecheX86.Hand.Prove.F5.InlineLoopsN.negIdx_toNat hbx' (by lia) (by lia)
  have hbpN : s.regs.rbp.toBitVec.toNat = A.toNat + 4 * (0 + args.length) := by
    rw [hbp, hAn, BitVec.toNat_sub, hr0]; simp only [BitVec.toNat_ofNat]; lia
  have hoff : (s.regs.rbp.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat = 4 * (0 + i) :=
    ConLecheX86.Hand.Prove.F5.InlineLoopsN.negIdx_addr hbpN hbxN hi (by lia)
  have hrdA : RdOK A (4 * (args.map (BitVec.ofNat 32)).length) := by
    rw [List.length_map]
    refine hfr.within ?_
    have hrl := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, hAn]; lia
  have hlen : i < (args.map (BitVec.ofNat 32)).length := by rw [List.length_map]; exact hi
  have hcell : ((args.map (BitVec.ofNat 32)).getD ((s.regs.rbp.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat / 4) 0#32).toNat = args[i] := by
    rw [hoff, show 4 * (0 + i) / 4 = i by lia, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hci32
  have hArgs : Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) = X86WP.Heap.pointsToWords32 A (args.map (BitVec.ofNat 32)) := by
    simp only [Args, ConLecheX86.Prove.F7.p32_eq]; rfl
  simp only [MemL, TailFr, hArgs] at hmem ⊢
  xrun hk
  refine wpS_callK (KView.withEnv W) (by xtgt) (appK_of_meets (KView.withEnv W) hC.keep hC.app 0)
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨a, args[i]⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HH)
    ?hmem ?h14 ?h15 ?hregs hw.rep ?hn ?htop ?hlo hneed ?hacc trivial harea hal hw.df ?hret ?hend
    (F := X86WP.Heap.pointsToWords32 A (args.map (BitVec.ofNat 32)) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
      (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 24 ∗
      (LCell raw (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R))))))
  case hmem =>
    simp only [KAt, Knot, TailFr, ConLecheX86.Prove.F7.p32_eq]
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [hw.r14]; exact G.args.1.1
  case h15 => show s.regs.r15.toBitVec = _; rw [hw.r15]; exact G.args.1.2.1
  case hregs =>
    refine ⟨?_, ?_, ha, hci⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = a
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax, Nat.mod_eq_of_lt hal32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hal32 (by decide))
    · show (BitVec.setWidth 64 ((args.map (BitVec.ofNat 32)).getD ((s.regs.rbp.toBitVec + s.regs.rbx.toBitVec * 4#64 - A).toNat / 4) 0#32)).toNat = args[i]
      rw [BitVec.toNat_setWidth, hcell]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hci32 (by decide))
  case hn => exact Nat.le_trans hw.fuel G.args.1.2.2.2.2.2.1
  case htop => exact Nat.le_trans hw.fuel G.args.1.2.2.2.2.2.1
  case hlo => exact G.args.1.2.2.2.2.2.2.1
  case hacc => exact KAcc.of_geom G.acc.1 hw.geo
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ct_end hg hw.r14 hw.r15 (absorb (absorb (absorb (absorb (absorb (absorb hm'))))))))
  case hret =>
    intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads
    have hmod' : Red.mkAppF2 a (args.toArray[i]'(by simpa using hi)) g.σ = .ok (w, σ') := hmod
    have hw' := hw.call (mk_step hi hmod') hrep' hgeo hext hφ hpads rfl rfl hw.df (s' := s) (g' := ⟨σ', x', φ'⟩)
    have hla' : ∀ h ∈ args, LiveE σ'.store h := fun h hh => ConLecheX86.Prove.F7.LiveE.ext hext (hla h hh)
    simp only [KAt, afterCall]
    xrun hk
    ·
      rename_i hb
      have hne : ¬ s.regs.rbx.toBitVec + 1#64 = 0#64 := by simpa using hb
      have hi' : i + 1 < args.length := by
        refine Nat.lt_of_le_of_ne hi fun h => hne ?_
        rw [hbx', ← h, show i + 1 - i = 1 by lia]; decide
      xcut (.mk ⟨σ', x', φ'⟩ args raw w (i + 1))
      · refine ⟨hw'.same rfl rfl rfl, hL.same rfl rfl rfl, hres.2, hla', trivial, hi', hres.1, ?_, hbp⟩
        show s.regs.rbx.toBitVec + 1#64 = _
        rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      · simp only [MemL, Knot, TailFr, hArgs] at hm ⊢
        xsep hm
      · show 17 * 2 ^ 40 + (args.length - (i + 1)) < 17 * 2 ^ 40 + (args.length - i)
        lia
    ·
      have hz : s.regs.rbx.toBitVec + 1#64 = 0#64 := by assumption
      have hl := ConLecheX86.Hand.Prove.F5.InlineLoopsN.negIdx_last hbx' (by lia) (by lia) hz
      have hi' : i + 1 = args.length := by lia
      xcut (.lamfree ⟨σ', x', φ'⟩ args raw w)
      · rw [hi'] at hw'
        exact ⟨hw'.next (mk_end _ _) rfl rfl rfl, hL.same rfl rfl rfl, hres.2, hres.1⟩
      · simp only [MemL, Knot, TailFr, hArgs] at hm ⊢
        xsep hm
      · show 16 * 2 ^ 40 < 17 * 2 ^ 40 + (args.length - i)
        lia

/-- **The routine's return.** -/
theorem out_retJ {s : MachineData} (v : Option (Handle × Nat)) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : s.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hres : unfoldLimHF2 E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d x.a.lim x.a.i x.σ = .ok (v, σ') ∧ resUW v σ' s.noMem ∧ KRep (KView.withEnv W) x.fe x' σ' ∧
      KGeom (KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' + costUW v ≤ x.φ ∧ KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : s.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) : (Ct W E).Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

set_option maxHeartbeats 4000000 in
theorem r_core {k : Nat} (hk : XInfixAt Code.code k) (g : St (KView.withEnv W)) (args : List Handle) (raw : Option Handle) (r : Handle) :
    Reg W E (.core g args raw r) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hw, hL, ha, hax, hφ⟩ := hpre
  have hroom := hL.room
  have hr0 := hL.r0n
  have hlow := hL.low
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have hent := memL_free (x := x) (R := R) (ra := ra) (t := t) (g := g) (args := args) (raw := raw) (b := s.regs.rsp.toBitVec) hr0 (by lia) hL.k32
  have hc : s.regs.rsp.toBitVec + s.regs.r13.toBitVec = s.regs.r13.toBitVec + s.regs.rsp.toBitVec := BitVec.add_comm _ _
  have hb : t.regs.rsp.toBitVec = s.regs.r13.toBitVec + s.regs.rsp.toBitVec + 40#64 := by
    rw [← hc, hL.top]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hc] at hr0
  have hrd : RdOK (s.regs.r13.toBitVec + s.regs.rsp.toBitVec) 48 := by
    refine hfr.within ?_
    have hrl := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, hr0]; lia
  xrun hk
  refine fun m0 hm0 => (?_ : wpS _ _ _ _ (Satisfies (MemA x R ra t g (s.regs.r13.toBitVec + s.regs.rsp.toBitVec)))) m0 ?_
  · simp only [MemA, TailFr]
    xrun hk
    xend
    refine out_retJ (some (r, 4096)) g.σ g.x g.φ ?_ hw.df ⟨rfl, rfl, rfl, rfl, hw.r14, hw.r15⟩ ⟨hw.step, ⟨hax, ha⟩, hw.rep, hw.geo, hw.ext, hφ, hw.pads⟩ ?_
    · show s.regs.r13.toBitVec + s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show m ⊨ _
      rw [hb]
      exact Satisfies.mono (none_mem (by rw [← hb]; lia)) hm
  · rw [← hc]; exact Satisfies.mono hent hm0

end ConLecheX86.F2.Prove.UwL
