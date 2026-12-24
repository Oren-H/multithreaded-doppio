import ConLecheX86.F2.Prove.UwL.RABase
import X86WP.Loop.Tactic

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack LimitCell FuelCell TowerCell)
open ConLecheX86.F2.Prove.F5.HLB (live_facts2 tag32u)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.UwL

variable {W : KView} {E : Env} {nc nd nm k : Nat} [XHost]

set_option maxHeartbeats 4000000 in
/-- The entry: five words pushed; no application: the count's end; an application: 1,104 bytes for the one walk. -/
theorem r_entry (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) : Reg W E .entry := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  subst hpre
  have hnu := hF.nu
  have hneed := hF.need
  have hok := hF.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hF.live
  obtain ⟨htag, -, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.i :=
    ConLecheX86.Prove.F7.UnfoldDef.zext32 hF.rdi h32
  have hB := hF.rdB
  have hS := hF.wrS
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ := hF.area.guard h40
  have hW : Way E x s (g0 x x.φ) (start E x) s := way0 rfl rfl hE.df hF.rep
  simp only [Knot, g0, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hF.r15] at hB
  rw [← hF.r14] at hS
  rw [← hF.r14, ← hF.r15, ConLecheX86.Prove.F7.UnfoldDef.frame_split40 h40]
  xrun hk
  ·
    have hb := ‹(BitVec.setWidth 8 _ == 5#8) = false›
    rw [hdx'] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    have hargs := ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna []
    xcut (.sldone x.a.i 0)
    · refine ⟨hW.regs rfl rfl hE.df, ⟨rfl, hdx'⟩, hF.r10, ?_, hdx', by trivial, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0,
        ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna⟩
      refine noRaw_of fun args hd nm us ha _ _ _ => rawBody_len (Or.inl ?_)
      rw [hargs] at ha; injection ha with ha; subst ha; rfl
    · simp only [MemA, TailFr, Knot, g0, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hF.r14, ← hF.r15]
      xnormt
      xsep hm
  ·
    have hb := ‹BitVec.setWidth 8 _ = 5#8›
    rw [hdx'] at hb
    have happ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    have h1104 : x.lo.toNat + 1104 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcut (.w2 x.a.i [])
    · obtain ⟨f, a, rfl⟩ := happ
      refine ⟨hW.regs rfl rfl hE.df, ⟨(sub40_1104 _).symm, hdx'⟩, by trivial, hF.r10, hdx', ?_, rfl, by simp, rfl, rfl, f, a, hv⟩
      simp only [List.length_nil]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [MemW, TailFr, Knot, g0, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, List.length_nil, List.map_nil,
        ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj, Nat.mul_zero, Nat.sub_zero]
      rw [← hF.r14, ← hF.r15]
      rw [walk_split1104 h1104] at hm
      xnorm_at hm
      xnormt
      xsep hm
    · simp only [List.length_nil]; lia

set_option maxHeartbeats 4000000 in
/-- The storing walk: two arguments a turn. -/
theorem r_w2 (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (cur : Handle) (A : List Handle) : Reg W E (.w2 cur A) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr12, hr10, hdx, hr9, hev, hle, hargs, hfn, f, a, hv⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hW.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  have hnu := hF.nu
  have hneed := hF.need
  have hok := hF.rep.1
  have hrl := t.regs.rsp.toBitVec.isLt
  have hnw : s.regs.rsp.toBitVec.toNat + 1024 < 2 ^ 64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwr : WrOK s.regs.rsp.toBitVec 1024 := by
    rw [hrsp]
    refine (hF.area.guard (slack := 1144) (by lia)).2.within ?_
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hB := hF.rdB
  rw [← h15] at hB
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have ha32 : a < 2 ^ 32 := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hva).2.2.2.2
  have hu1' : x.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : x.x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := hu2
  have hval1 : x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdx]; exact hu2'
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
  have hw4 : WrOK (s.regs.r9.toBitVec - 4#64) 4 := by
    refine hwr.within ?_
    rw [hr9]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hw8 : WrOK (s.regs.r9.toBitVec - 8#64) 4 := by
    refine hwr.within ?_
    rw [hr9]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  simp only [MemW]
  rw [walk_split hle hnw, ← hr9, ← sepConj_assoc (TailFr ra t _)]
  simp only [Knot, g0, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    have hback := ‹s.regs.r9.toBitVec - 8#64 = s.regs.rsp.toBitVec›
    have hj : A.length = 254 := back_len hle hnw (by rw [← hr9]; exact hback)
    have hfn5 := ‹BitVec.setWidth 8 _ = 5#8›
    rw [hfv] at hfn5
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hfn5
    obtain ⟨hf', -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    have hargs2 : Red.appArgsAccS x.σ.store x.a.i [] = Red.appArgsAccS x.σ.store f' (a' :: a :: A) := by
      rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hvf hf']
    xcut .wback
    · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, ?_, app_of_args hF.live (fun h => ?_)⟩
      · refine noRaw_of fun args hd nm us ha _ _ _ => rawBody_len (Or.inr ?_)
        rw [hargs2] at ha
        have := argsS_len ha
        simp only [List.length_cons] at this; lia
      · rw [hargs2] at h
        have := argsS_len h
        simp only [List.length_cons, List.length_nil] at this; lia
    · simp only [MemW, Knot, g0, KCells, StoreCells2, List.length_nil, List.map_nil, ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj,
        Nat.mul_zero, Nat.sub_zero]
      rw [← h15]
      refine Satisfies.mono ?_ (Satisfies.mono (back_ent hback hj (by simp)) hm)
      xent
    · lia
  ·
    have hfn5 := ‹BitVec.setWidth 8 _ = 5#8›
    have hne := ‹(s.regs.r9.toBitVec - 8#64 == s.regs.rsp.toBitVec) = false›
    rw [hfv] at hfn5
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hfn5
    obtain ⟨hw1, hw2⟩ := hflf
    have hw1' : x.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    have hw2' : x.x.img.us.getD (f + 2) 0#32 = BitVec.ofNat 32 a' := hw2
    obtain ⟨hf', ha', hlf', hla'⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf'32
    have hval2 : x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 2) 0#32 =
        BitVec.ofNat 32 a' := by rw [hfv]; exact hw2'
    have hj : A.length ≠ 254 := by
      intro hj
      have e : s.regs.r9.toBitVec - 8#64 = s.regs.rsp.toBitVec := by rw [hr9, hj]; exact back_eq _
      simp [e] at hne
    have hr9' : s.regs.r9.toBitVec - 8#64 = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * (A.length + 1 + 1)) := by
      rw [hr9, addr_sub8 (by lia) hnw]
    have hargs2 : Red.appArgsAccS x.σ.store x.a.i [] = Red.appArgsAccS x.σ.store f' (a' :: a :: A) := by
      rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hvf hf']
    have hfn2 : Red.appFnS x.σ.store x.a.i = Red.appFnS x.σ.store f' := by
      rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
    xrun hk
    ·
      have hb' := ‹BitVec.setWidth 8 _ = 5#8›
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.w2 f' (a' :: a :: A))
      · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr12, hr10, hf'v, hr9', ?_, ?_, hargs2, hfn2, f'', a'', hvf'⟩ <;>
          simp only [List.length_cons] <;> lia
      · simp only [MemW, Knot, g0, KCells, StoreCells2, List.length_cons, List.map_cons]
        rw [addr_sub8 (by lia) hnw, show 1024 - 4 * (A.length + 1 + 1) = 1016 - 4 * A.length by lia, ← hr9, ← cells_two, ← h15, ← hval1, ← hval2]
        xsep hm
      · simp only [List.length_cons]; lia
    ·
      have hb' := ‹(BitVec.setWidth 8 _ == 5#8) = false›
      rw [hf'v] at hb'
      have hna' := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.wdone f' (a' :: a :: A))
      · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hf'v, hr9', ?_, ?_,
          by rw [hargs2, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvf' hna'],
          by rw [hfn2, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna']⟩ <;>
          simp only [List.length_cons] <;> lia
      · simp only [MemW, Knot, g0, KCells, StoreCells2, List.length_cons, List.map_cons]
        rw [addr_sub8 (by lia) hnw, show 1024 - 4 * (A.length + 1 + 1) = 1016 - 4 * A.length by lia, ← hr9, ← cells_two, ← h15, ← hval1, ← hval2]
        xsep hm
      · lia
  ·
    have hb := ‹(BitVec.setWidth 8 _ == 5#8) = false›
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    have hr9' : s.regs.r9.toBitVec - 4#64 = s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * (A.length + 1)) := by
      rw [hr9, addr_sub4 (by lia) hnw]
    xcut (.wdone f (a :: A))
    · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hfv, hr9', ?_, ?_,
        by rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvf hna],
        by rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]⟩ <;>
        simp only [List.length_cons] <;> lia
    · simp only [MemW, Knot, g0, KCells, StoreCells2, List.length_cons, List.map_cons]
      rw [walk_join1 hle hnw, addr_sub4 (by lia) hnw, ← hr9, ConLecheX86.Prove.Store.pointsToWords32_cons, addr_m4p4, ← h15, ← hval1]
      xsep hm
    · lia

end ConLecheX86.F2.Prove.UwL
