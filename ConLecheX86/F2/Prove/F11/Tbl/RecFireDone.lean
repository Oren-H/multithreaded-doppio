import ConLecheX86.F2.Prove.F11.Tbl.RecFireEnd
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

/-! ## u32 cells as 64-bit words -/

/-- Two u32 cells, low first, as one 64-bit word. -/
def pairs : List (BitVec 32) → List (BitVec 64)
  | a :: b :: r => (b ++ a) :: pairs r
  | _ => []

theorem pairs_length : ∀ D : List (BitVec 32), D.length % 2 = 0 → (pairs D).length = D.length / 2
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    simp only [pairs, List.length_cons] at h ⊢
    rw [pairs_length r (by omega)]; omega

theorem ext_lo (a b : BitVec 32) : (b ++ a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt; omega

theorem ext_hi (a b : BitVec 32) : (b ++ a).extractLsb' 32 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt; omega

theorem ibList_pairs : ∀ (L : BitVec 64) (D : List (BitVec 32)), D.length % 2 = 0 →
    IbList L D = (L ↦₆₄* pairs D)
  | _, [], _ => rfl
  | _, [_], h => by simp at h
  | L, a :: b :: r, h => by
    have ih := ibList_pairs (L + 8#64) r (by simp only [List.length_cons] at h; omega)
    show ((L ↦₃₂ a) ∗ (((L + 4#64) ↦₃₂ b) ∗ IbList (L + 4#64 + 4#64) r)) =
      ((L ↦₆₄ (b ++ a)) ∗ ((L + 8#64) ↦₆₄* pairs r))
    rw [pointsTo64_halves, ext_lo, ext_hi, show L + 4#64 + 4#64 = L + 8#64 by bv_omega, ih, sepConj_assoc]

theorem u32At_cons2 (w : BitVec 64) (ws : List (BitVec 64)) (j : Nat) :
    u32At (w :: ws) (j + 2) = u32At ws j := by
  unfold u32At
  rw [show (j + 2) % 2 = j % 2 by omega, show (j + 2) / 2 = j / 2 + 1 by omega]
  simp only [lo32, hi32, List.getD_cons_succ]

theorem u32At_pairs : ∀ (D : List (BitVec 32)) (j : Nat), D.length % 2 = 0 → j < D.length →
    u32At (pairs D) j = D.getD j 0#32
  | [], _, _, h => by simp at h
  | [_], _, h, _ => by simp at h
  | a :: b :: r, 0, _, _ => by
    show BitVec.setWidth 32 (((b ++ a) :: pairs r).getD 0 0#64) = a
    exact BitVec.setWidth_append_eq_right
  | a :: b :: r, 1, _, _ => by
    show BitVec.setWidth 32 ((((b ++ a) :: pairs r).getD 0 0#64) >>> 32) = b
    exact hi32_hi_append b a
  | a :: b :: r, j + 2, h, hj => by
    rw [pairs, u32At_cons2, u32At_pairs r j (by simp only [List.length_cons] at h; omega)
      (by simp only [List.length_cons] at hj; omega)]
    simp only [List.getD_cons_succ]

theorem getD_app_l {l1 l2 : List (BitVec 32)} {j : Nat} (h : j < l1.length) :
    (l1 ++ l2).getD j 0#32 = l1.getD j 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {l1 l2 : List (BitVec 32)} {j : Nat} (h : l1.length ≤ j) :
    (l1 ++ l2).getD j 0#32 = l2.getD (j - l1.length) 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_u32s {hs : List Handle} {j : Nat} (h : j < hs.length) (hb : hs[j] < 2 ^ 32) :
    ((u32s hs).getD j 0#32).toNat = hs[j] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
    Option.getD_some, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

theorem w0_toNat (n : Nat) (hn : n < 2 ^ 32) : (w0Of n).toNat = 2 ^ 32 * n + 1 := by
  have e1 : (BitVec.ofNat 64 n <<< 32).toNat = 2 ^ 32 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold w0Of
  rw [BitVec.toNat_or, e1, show (1#64).toNat = 1 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2 ^ 32)]

theorem w0_lo (n : Nat) (hn : n < 2 ^ 32) : BitVec.setWidth 32 (w0Of n) = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, w0_toNat n hn]
  show _ = 1
  omega

theorem w0_hi (n : Nat) (hn : n < 2 ^ 32) : (BitVec.setWidth 32 (w0Of n >>> 32)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, w0_toNat n hn, Nat.shiftRight_eq_div_pow]
  omega

abbrev fireCells (lvls ps : List Handle) : List (BitVec 32) :=
  (u32s lvls ++ pad1 lvls.length) ++ (BitVec.ofNat 32 ps.length :: u32s ps) ++ pad2 ps.length

theorem fireCells_length (lvls ps : List Handle) :
    (fireCells lvls ps).length = 2 * ((lvls.length + 1) / 2) + 1 + ps.length + (ps.length + 1) % 2 := by
  simp only [fireCells, List.length_append, List.length_map, pad1, pad2, List.length_replicate, List.length_cons]
  omega

theorem fire_at (lvls ps : List Handle) (hl : lvls.length < 2 ^ 32) (hp : ps.length < 2 ^ 32)
    (hbl : ∀ j (hj : j < lvls.length), lvls[j] < 2 ^ 32) (hbp : ∀ j (hj : j < ps.length), ps[j] < 2 ^ 32) :
    FireAt (.nested lvls ps) (w0Of lvls.length :: pairs (fireCells lvls ps)) := by
  have hDl := fireCells_length lvls ps
  have hev : (fireCells lvls ps).length % 2 = 0 := by omega
  have hU : ∀ j, j < (fireCells lvls ps).length →
      u32At (w0Of lvls.length :: pairs (fireCells lvls ps)) (2 + j) = (fireCells lvls ps).getD j 0#32 := by
    intro j hj; rw [Nat.add_comm, u32At_cons2, u32At_pairs _ j hev hj]
  have hL1 : (u32s lvls).length = lvls.length := List.length_map _
  have hP1 : (pad1 lvls.length).length = lvls.length % 2 := List.length_replicate
  have hD1 : (u32s lvls ++ pad1 lvls.length).length = 2 * ((lvls.length + 1) / 2) := by
    rw [List.length_append, hL1, hP1]; omega
  have hC : (u32s lvls ++ pad1 lvls.length ++ (BitVec.ofNat 32 ps.length :: u32s ps)).length =
      2 * ((lvls.length + 1) / 2) + 1 + ps.length := by
    rw [List.length_append, hD1, List.length_cons, List.length_map]; omega
  unfold FireAt
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32, List.getD_cons_zero]; exact w0_lo _ hl
  · simp only [hi32, List.getD_cons_zero]; exact w0_hi _ hl
  · intro j hj
    rw [hU j (by omega), fireCells, getD_app_l (by omega), getD_app_l (by omega), getD_app_l (by omega)]
    exact getD_u32s hj (hbl j hj)
  · rw [show 2 + 2 * ((lvls.length + 1) / 2) = 2 + 2 * ((lvls.length + 1) / 2) + 0 from rfl,
      Nat.add_assoc, hU _ (by omega), fireCells, getD_app_l (by omega), getD_app_r (by omega), hD1, Nat.add_sub_cancel_left,
      List.getD_cons_zero, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [show 2 + 2 * ((lvls.length + 1) / 2) + 1 + j = 2 + (2 * ((lvls.length + 1) / 2) + (j + 1)) by omega,
      hU _ (by omega), fireCells, getD_app_l (by omega), getD_app_r (by omega), hD1, Nat.add_sub_cancel_left,
      List.getD_cons_succ]
    exact getD_u32s hj (hbp j hj)
  · rw [List.length_cons, pairs_length _ hev]
    omega

/-! ## The region `.done` -/

variable [XHost] (T : TierI)

theorem cells_eq (a : IArgs T RfA) (g : NG T) (hlen : g.ps.length = g.np T a) :
    g.D2 T a ++ pad2 (g.np T a) = fireCells g.lvls g.ps := by
  unfold ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 fireCells; rw [hlen]

set_option maxHeartbeats 4000000 in
theorem r_done {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T RfA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : NG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.done g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hlen, hM, hrtE⟩ := hpre
  obtain ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, -, hext2, -, -, hls, -, hpl, hA32, hl32, hfr, hfr8, -, -⟩ := hN
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hRacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have hwf := hrep.1.wf2
  have har := hrep.1.arena
  obtain ⟨-, hlvv, -, -, -⟩ := lsnode hwf har (hext2.viewLs? hls)
  have hbl : ∀ j (hj : j < g.lvls.length), g.lvls[j] < 2 ^ 32 := by
    intro j hj; rw [← hlvv j hj]; exact BitVec.isLt _
  have hbp : ∀ j (hj : j < g.ps.length), g.ps[j] < 2 ^ 32 := by
    intro j hj
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpl _ (List.getElem_mem hj))
    exact (enode hwf har hv).2.2.2
  have hp32 : g.ps.length < 2 ^ 32 := by
    rw [hlen]; show g.args.length - nIOf T a < 2 ^ 32; omega
  have hcells := cells_eq T a g hlen
  delta Saved Rest Loc3
  xrun hk
  xend
  refine fin_ret T (.nested g.lvls g.ps) g.σ g.x g.φ g.rt (r := s.regs.rsp.toBitVec)
    (O := memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗ ((g.fr ↦₆₄ w0Of g.lvls.length) ∗
      IbList (g.fr + 8#64) (g.D2 T a ++ pad2 (g.np T a))))
    htsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ (by omega) ?_ ?_
  · refine ⟨hM, ⟨(fun h => nomatch h), ?_⟩, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩
    intro l p h
    cases h
    exact hpl
  · show _ ⊢ RoomWith a.rt g.rt g.fr (fireBytes (.nested g.lvls g.ps))
      (∃∗ fw : List (BitVec 64), ⌜FireAt (.nested g.lvls g.ps) fw ∧ g.fr.toNat % 8 = 0⌝ ∗ (g.fr ↦₆₄* fw))
    unfold RoomWith
    have hz : g.rt.toNat - (g.fr.toNat + fbOf g.lvls.length (g.np T a)) = 0 := by
      rw [hrtE]; exact Nat.sub_self _
    have hle : g.fr.toNat + fbOf g.lvls.length (g.np T a) ≤ g.rt.toNat := by
      rw [hrtE]; exact Nat.le_refl _
    rw [fireBytes_eq, hlen, pure_sepConj_of_true ⟨hfr, hle⟩, hz, memRegion_zero, sepConj_emp, hcells]
    refine sepConj_mono_right ?_
    rw [ibList_pairs _ _ (by rw [fireCells_length]; omega)]
    refine SepProp.entails_trans (SepProp.pure_intro (And.intro (fire_at g.lvls g.ps hl32 hp32 hbl hbp) hfr8)) ?_
    exact sepExists_intro
      (P := fun fw : List (BitVec 64) => ⌜FireAt (.nested g.lvls g.ps) fw ∧ g.fr.toNat % 8 = 0⌝ ∗ (g.fr ↦₆₄* fw))
      (w0Of g.lvls.length :: pairs (fireCells g.lvls g.ps))
  · have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _)))))) hm
    rw [locals2] at hm2
    rw [locals5]
    xsep hm2

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
