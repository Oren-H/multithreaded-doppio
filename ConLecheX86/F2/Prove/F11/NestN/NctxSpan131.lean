import ConLecheX86.F2.Prove.F11.NestN.NctxPre
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRegion
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)

variable [XHost]

/-- A span given by its length is the span between its two ends. -/
theorem rb_ptr {a b : BitVec 64} {len : Nat} (h : b.toNat - a.toNat = len) :
    RoomBytes a len ⊢ RoomBytes a (b.toNat - a.toNat) := by
  rw [h]; exact Entails.refl _

/-- Owned bytes given by their length are the span between their two ends. -/
theorem mr_ptr {a b : BitVec 64} {len : Nat} (h : b.toNat - a.toNat = len) :
    memRegion a len ⊢ RoomBytes a (b.toNat - a.toNat) := by
  rw [h]; exact memRegion_entails_roomBytes a _

omit [XHost] in
theorem toNat_add_ofNat_of_lt (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hk : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt h

/-- **The room spans of `ctxSig.out` from the pieces the region holds at the return.** The pieces in address
order: the three arrays, the pad, `ib_open_pis`' two gaps around the fvars array, `ib_nest_holes`' two gaps around
the hole list. -/
theorem ctx_span (C rt0 grt rdx rt1 H rt4 : BitVec 64) (n np nh : Nat)
    (hX0 : rt0.toNat = C.toNat)
    (htop : C.toNat + round8 (128 + 12 * n) = grt.toNat)
    (hdxlo : grt.toNat ≤ rdx.toNat) (hdxhi : rdx.toNat + 4 * np ≤ rt1.toNat)
    (hHlo : rt1.toNat ≤ H.toNat) (hHhi : H.toNat + 4 * nh ≤ rt4.toNat) :
    RoomBytes (aNm C) (4 * n) ∗ RoomBytes (aIx C n) (4 * n) ∗ RoomBytes (aFm C n) (4 * n) ∗ Pad C n ∗
      memRegion grt (rdx.toNat - grt.toNat) ∗ RoomBytes rdx (4 * np) ∗
      memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
      memRegion rt1 (H.toNat - rt1.toNat) ∗ RoomBytes H (4 * nh) ∗
      memRegion (H + BitVec.ofNat 64 (4 * nh)) (rt4.toNat - (H.toNat + 4 * nh))
    ⊢ RoomBytes rt0 (C.toNat - rt0.toNat) ∗ RoomBytes (C + 128#64) (rt4.toNat - (C.toNat + 128)) := by
  have hr8 : 128 + 12 * n ≤ round8 (128 + 12 * n) := by unfold round8; omega
  have hglt := grt.isLt
  have hrt4 := rt4.isLt
  have hN : C.toNat + round8 (128 + 12 * n) < 2 ^ 64 := by omega
  have e0 : (C + 128#64).toNat = C.toNat + 128 := toNat_add_ofNat_of_lt C 128 (by omega)
  have e1 : (aIx C n).toNat = C.toNat + 128 + 4 * n := by
    show (C + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n)).toNat = _
    rw [toNat_add_ofNat_of_lt _ _ (by rw [toNat_add_ofNat_of_lt C 128 (by omega)]; omega),
      toNat_add_ofNat_of_lt C 128 (by omega)]
  have e2 : (aFm C n).toNat = C.toNat + 128 + 8 * n := by
    show (aIx C n + BitVec.ofNat 64 (4 * n)).toNat = _
    rw [toNat_add_ofNat_of_lt _ _ (by rw [e1]; omega), e1]; omega
  have e3 : (C + BitVec.ofNat 64 (128 + 12 * n)).toNat = C.toNat + (128 + 12 * n) :=
    toNat_add_ofNat_of_lt C _ (by omega)
  have e6 : (rdx + BitVec.ofNat 64 (4 * np)).toNat = rdx.toNat + 4 * np :=
    toNat_add_ofNat_of_lt rdx _ (by have := rt1.isLt; omega)
  have e9 : (H + BitVec.ofNat 64 (4 * nh)).toNat = H.toNat + 4 * nh :=
    toNat_add_ofNat_of_lt H _ (by omega)
  have eNm : aNm C = C + 128#64 := rfl
  have hempty : RoomBytes rt0 (C.toNat - rt0.toNat) = emp := by rw [hX0, Nat.sub_self, roomBytes_zero]
  rw [hempty, emp_sepConj]
  have htile := roomChain_span (a := C + 128#64)
    (bs := [aIx C n, aFm C n, C + BitVec.ofNat 64 (128 + 12 * n), grt, rdx,
      rdx + BitVec.ofNat 64 (4 * np), rt1, H, H + BitVec.ofNat 64 (4 * nh)]) (rt := rt4)
    (by
      simp only [AddrChain, e0, e1, e2, e3, e6, e9]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  have hrt : rt4.toNat - (C + 128#64).toNat = rt4.toNat - (C.toNat + 128) := by rw [e0]
  rw [hrt] at htile
  refine entails_trans ?_ htile
  simp only [roomChain_cons, roomChain_nil]
  rw [eNm]
  refine sepConj_mono (rb_ptr (by rw [e0, e1]; omega)) (sepConj_mono (rb_ptr (by rw [e1, e2]; omega))
    (sepConj_mono (rb_ptr (by rw [e2, e3]; omega)) (sepConj_mono ?_ (sepConj_mono (mr_ptr rfl)
      (sepConj_mono (rb_ptr (by rw [e6]; omega)) (sepConj_mono (mr_ptr (by rw [e6]))
        (sepConj_mono (mr_ptr rfl) (sepConj_mono (rb_ptr (by rw [e9]; omega)) (mr_ptr (by rw [e9]))))))))))
  unfold Pad
  exact mr_ptr (by rw [e3]; omega)

omit [XHost] in
/-- The pieces of `ctx_span` in the order the region holds them (the four arrays as one `ArrRoom`). -/
theorem reorder_span {A B C D P G1 G2 GA RH GB : SepProp} :
    (A ∗ B ∗ C ∗ D) ∗ P ∗ G1 ∗ G2 ∗ GA ∗ RH ∗ GB ⊢ A ∗ C ∗ D ∗ P ∗ G1 ∗ B ∗ G2 ∗ GA ∗ RH ∗ GB := by
  xent

/-- **`ctx_span` with the four arrays as the one atom `ArrRoom`** the pre-holes freeze leaves. -/
theorem ctx_span_arr (C rt0 grt rdx rt1 H rt4 : BitVec 64) (n np nh : Nat)
    (hX0 : rt0.toNat = C.toNat)
    (htop : C.toNat + round8 (128 + 12 * n) = grt.toNat)
    (hdxlo : grt.toNat ≤ rdx.toNat) (hdxhi : rdx.toNat + 4 * np ≤ rt1.toNat)
    (hHlo : rt1.toNat ≤ H.toNat) (hHhi : H.toNat + 4 * nh ≤ rt4.toNat) :
    ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
      memRegion grt (rdx.toNat - grt.toNat) ∗
      memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
      memRegion rt1 (H.toNat - rt1.toNat) ∗ RoomBytes H (4 * nh) ∗
      memRegion (H + BitVec.ofNat 64 (4 * nh)) (rt4.toNat - (H.toNat + 4 * nh))
    ⊢ RoomBytes rt0 (C.toNat - rt0.toNat) ∗ RoomBytes (C + 128#64) (rt4.toNat - (C.toNat + 128)) := by
  unfold ArrRoom
  exact entails_trans reorder_span (ctx_span C rt0 grt rdx rt1 H rt4 n np nh hX0 htop hdxlo hdxhi hHlo hHhi)

/-- **The record closed after the holes call, with the hole list's bytes kept**: `nctxFix_freezes` with the
hole list held a second time (a read-only cell may be held twice) as the span `[H, H + 4 |hs|)`. -/
theorem nctxFix_freezes_room (C H : BitVec 64) (ctx : NestCtx) (hs : List Handle)
    (hlen : hs.length = ctx.names.length) (hlt : ∀ x ∈ hs, x < 2 ^ 32)
    (hrd : RdOK H (4 * (hs.map (BitVec.ofNat 32)).length)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    Freezes (Nest.NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ H) ∗ IbList H (hs.map (BitVec.ofNat 32)))
      (NctxFix C ctx hs ∗ RoomBytes H (4 * hs.length)) := by
  refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.mono (Pro := Nest.NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ᵣ H) ∗ HsRO H hs) ?_ ?_
  · refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.of_roPlain (roPlain_nctxPre _ _)) ?_
    exact ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.pointsTo64 _ _)
      (freezes_hsRO _ _ _ (map_ofNat_toNat hs hlt) hrd)
  · refine entails_trans (sepConj_mono_right (sepConj_mono_right (ConLecheX86.F2.Prove.F11.NestN.NctxRet.hsRO_room H hs hb))) ?_
    refine entails_trans (by xent : (Nest.NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ᵣ H) ∗
        (HsRO H hs ∗ RoomBytes H (4 * hs.length))) ⊢
      (Nest.NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ᵣ H) ∗ HsRO H hs) ∗ RoomBytes H (4 * hs.length)) ?_
    exact sepConj_mono_left (nctxFix_of_pre C H ctx hs hlen)

omit [XHost] in
theorem sat_drop131 {P X : SepProp} {m : Mem 64} (h : m ⊨ P ∗ X) : m ⊨ P := by
  obtain ⟨hh, ⟨h1, h2, hd, rfl, hP, -⟩, hk⟩ := h
  refine ⟨h1, hP, fun a c hc => hk a c ?_⟩
  simp only [Heap.union, hc, Option.or]

omit [XHost] in
theorem sat_sepExists131 {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨h, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, h, hx, hk⟩

omit [XHost] in
theorem sat_pure131 {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨h, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, h, hp.2, hk⟩

theorem close_mem_room {m : Mem 64} {C : BitVec 64} {ctx : NestCtx} {hs : List Handle}
    {rt0 grt rdx rt1 rt4 : BitVec 64} {n np lnm lpv lnx lfm : Nat}
    {Kc Kw Ir Lo Lps Z1 Z2 Z3 Z4 Z5 RO F40 F32 F24 F16 F8 Fr Hd R : SepProp}
    (hlen : hs.length = ctx.names.length)
    (hrd : ∀ H : BitVec 64, rt1.toNat ≤ H.toNat → H.toNat + 4 * hs.length ≤ rt4.toNat →
      RdOK H (4 * hs.length))
    (hX0 : rt0.toNat = C.toNat) (htop : C.toNat + round8 (128 + 12 * n) = grt.toNat)
    (hdxlo : grt.toNat ≤ rdx.toNat) (hdxhi : rdx.toNat + 4 * np ≤ rt1.toNat)
    (hl1 : lnm = n) (hl2 : lpv = np) (hl3 : lnx = n) (hl4 : lfm = n)
    (hm : m ⊨ Kc ∗ Kw ∗ Ir ∗
      (Nest.NctxPre C ctx ∗ (∃∗ H : BitVec 64, ((C + 72#64) ↦₆₄ H) ∗ ConLecheX86.F2.Prove.F11.Nest.ListOut rt1 rt4 H hs)) ∗
      Lo ∗ ArrRoom (aNm C) rdx (aIx C n) (aFm C n) lnm lpv lnx lfm ∗ Lps ∗ (Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5) ∗ RO ∗
      (memRegion grt (rdx.toNat - grt.toNat) ∗
        memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np))) ∗
      F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Hd ∗ Pad C n ∗ R) :
    m ⊨ F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗
      (NctxFix C ctx hs ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗ RoomBytes rt0 (C.toNat - rt0.toNat) ∗
        RoomBytes (C + 128#64) (rt4.toNat - (C.toNat + 128))) ∗ Lo ∗ R := by
  subst lnm lpv lnx lfm
  have h1 := Satisfies.mono (by xent :
    (Kc ∗ Kw ∗ Ir ∗
      (Nest.NctxPre C ctx ∗ (∃∗ H : BitVec 64, ((C + 72#64) ↦₆₄ H) ∗ ConLecheX86.F2.Prove.F11.Nest.ListOut rt1 rt4 H hs)) ∗
      Lo ∗ ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Lps ∗ (Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5) ∗ RO ∗
      (memRegion grt (rdx.toNat - grt.toNat) ∗
        memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np))) ∗
      F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Hd ∗ Pad C n ∗ R) ⊢
    Nest.NctxPre C ctx ∗ (∃∗ H : BitVec 64, ((C + 72#64) ↦₆₄ H) ∗ ConLecheX86.F2.Prove.F11.Nest.ListOut rt1 rt4 H hs) ∗
      (F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗
        ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
        memRegion grt (rdx.toNat - grt.toNat) ∗
        memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
        Lo ∗ R ∗ Lps ∗ Hd)) hm
  rw [sepExists_sepConj, sepConj_sepExists] at h1
  obtain ⟨H, h2⟩ := sat_sepExists131 h1
  unfold ConLecheX86.F2.Prove.F11.Nest.ListOut at h2
  have h3 := Satisfies.mono (by xent :
    (Nest.NctxPre C ctx ∗ ((((C + 72#64) ↦₆₄ H) ∗
      (⌜rt1.toNat ≤ H.toNat ∧ H.toNat + 4 * hs.length ≤ rt4.toNat ∧ (∀ h ∈ hs, h < 2 ^ 32)⌝ ∗
        (memRegion rt1 (H.toNat - rt1.toNat) ∗ IbList H (hs.map (BitVec.ofNat 32)) ∗
          memRegion (H + BitVec.ofNat 64 (4 * hs.length)) (rt4.toNat - (H.toNat + 4 * hs.length))))) ∗
      (F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗
        ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
        memRegion grt (rdx.toNat - grt.toNat) ∗
        memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
        Lo ∗ R ∗ Lps ∗ Hd))) ⊢
    ⌜rt1.toNat ≤ H.toNat ∧ H.toNat + 4 * hs.length ≤ rt4.toNat ∧ (∀ h ∈ hs, h < 2 ^ 32)⌝ ∗
      ((Nest.NctxPre C ctx ∗ ((C + 72#64) ↦₆₄ H) ∗ IbList H (hs.map (BitVec.ofNat 32))) ∗
        (F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗
          ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
          memRegion grt (rdx.toNat - grt.toNat) ∗
          memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
          memRegion rt1 (H.toNat - rt1.toNat) ∗
          memRegion (H + BitVec.ofNat 64 (4 * hs.length)) (rt4.toNat - (H.toNat + 4 * hs.length)) ∗
          Lo ∗ R ∗ Lps ∗ Hd))) h2
  obtain ⟨⟨hlo, hhi, hlt⟩, h4⟩ := sat_pure131 h3
  have hrd' : RdOK H (4 * (hs.map (BitVec.ofNat 32)).length) := by
    rw [List.length_map]; exact hrd H hlo hhi
  have hb : 4 * hs.length ≤ 2 ^ 64 := by have := rt4.isLt; omega
  have h5 := ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sat (nctxFix_freezes_room C H ctx hs hlen hlt hrd' hb) h4
  refine sat_drop131 (X := Lps ∗ Hd) (Satisfies.mono (entails_trans (by xent :
    (NctxFix C ctx hs ∗ RoomBytes H (4 * hs.length)) ∗
        (F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗
          ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
          memRegion grt (rdx.toNat - grt.toNat) ∗
          memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
          memRegion rt1 (H.toNat - rt1.toNat) ∗
          memRegion (H + BitVec.ofNat 64 (4 * hs.length)) (rt4.toNat - (H.toNat + 4 * hs.length)) ∗
          Lo ∗ R ∗ Lps ∗ Hd) ⊢
      (F40 ∗ F32 ∗ F24 ∗ F16 ∗ F8 ∗ Fr ∗ Kc ∗ Kw ∗ Ir ∗ RO ∗
        (NctxFix C ctx hs ∗ Z1 ∗ Z2 ∗ Z3 ∗ Z4 ∗ Z5 ∗
          (ArrRoom (aNm C) rdx (aIx C n) (aFm C n) n np n n ∗ Pad C n ∗
            memRegion grt (rdx.toNat - grt.toNat) ∗
            memRegion (rdx + BitVec.ofNat 64 (4 * np)) (rt1.toNat - (rdx.toNat + 4 * np)) ∗
            memRegion rt1 (H.toNat - rt1.toNat) ∗ RoomBytes H (4 * hs.length) ∗
            memRegion (H + BitVec.ofNat 64 (4 * hs.length)) (rt4.toNat - (H.toNat + 4 * hs.length)))) ∗
        Lo ∗ R) ∗ (Lps ∗ Hd)) (sepConj_mono_left ?_)) h5)
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left ?_))))))))))
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right ?_)))))
  exact ctx_span_arr C rt0 grt rdx rt1 H rt4 n np hs.length hX0 htop hdxlo hdxhi hlo hhi

end ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf
