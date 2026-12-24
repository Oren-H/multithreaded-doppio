import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove

variable [XHost]

theorem SrcIs.movT {W : Tables2} (hg : (goC W).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (hk : (kidC W).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (src : Store) (sb : Nat) (old : List (BitVec 32)) :
    SrcIs (ConLecheX86.F2.Prove.Cap16.movT W src sb old) src sb (scrOf W src sb old) := ⟨W, src, sb, old, hg, hk, rfl, HEq.rfl, rfl, rfl⟩

theorem SrcIs.len {V : Tables2} {src : Store} {sb : Nat} {sc : Scr V} (h : SrcIs V src sb sc) {st : Store} {img : StoreImg2} {vi : V.Img}
    (hv : V.ok st img vi) : (sc.cur vi).length = sc.old.length := by
  obtain ⟨W, src', sb', old, -, -, hV, hsc, -, -⟩ := h
  subst hV
  obtain rfl := eq_of_heq hsc
  exact hv.2.len

omit [XHost] in
/-- The limit is the store's capacity, which an extension keeps. -/
theorem limit_of_ext {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img') (hX : Store.Ext st st') :
    img'.limit = img.limit := by rw [hok'.limit, hok.limit, hX.cap]

theorem goCall_meets (V : Tables2) : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨-, -, -, ⟨-, W, src, sb, old, hg, -, hV, hsc, hs, hb⟩, -⟩ := id hargs
  subst hV
  have key : ({ goCallC (ConLecheX86.F2.Prove.Cap16.movT W src sb old) with
      args := fun x t => (goCallC (ConLecheX86.F2.Prove.Cap16.movT W src sb old)).args x t ∧ x.src = src ∧ x.sb = sb ∧ x.sus = scrOf W src sb old } :
      Contract (CallArgs (ConLecheX86.F2.Prove.Cap16.movT W src sb old))).Meets 0 (Kraken.Labels.label! "cap_promote_go") := by
    refine Contract.Meets.refine hg ?_
    rintro ⟨src0, sus0, st, img, vi, sb0, lim, lo, lr⟩ t _ _ ⟨hargs, h1, h2, h3⟩ ⟨ha1, ha2, ha3, ha4⟩ _
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    obtain ⟨g1, ⟨g2, gm⟩, g3, ⟨g4, -⟩, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hargs
    refine ⟨⟨src0, old, vi.2, st, img, vi.1, sb0, lim, lo, lr⟩, SepProp.emp, ?_, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, gm⟩,
      ⟨ha1, ha2, ha3, ?_⟩, ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [SepProp.sepConj_emp]
      exact entails_refl _
    · show WrOK _ (4 * vi.2.length)
      rw [gm.len]
      exact ha4
    · intro s
      rw [SepProp.sepConj_emp]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun sus' => pure_elim fun hφ => ?_
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, -⟩ := hφ
      have hl := limit_of_ext g1 p2 p1.ext
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (vi', sus') ?_))
      exact Entails.pure_right ⟨p1, p2, ⟨p3, by rw [hl]; exact p13⟩, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ (entails_refl _)
  exact key x R ra t hcall ⟨hargs, hs, hb, eq_of_heq hsc⟩ hacc hstk

theorem kidCall_meets (V : Tables2) : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨-, -, -, ⟨-, W, src, sb, old, -, hk, hV, hsc, hs, hb⟩, -⟩ := id hargs
  subst hV
  have key : ({ kidCallC (ConLecheX86.F2.Prove.Cap16.movT W src sb old) with
      args := fun x t => (kidCallC (ConLecheX86.F2.Prove.Cap16.movT W src sb old)).args x t ∧ x.src = src ∧ x.sb = sb ∧ x.sus = scrOf W src sb old } :
      Contract (CallArgs (ConLecheX86.F2.Prove.Cap16.movT W src sb old))).Meets 0 (Kraken.Labels.label! "cap_promote_kid") := by
    refine Contract.Meets.refine hk ?_
    rintro ⟨src0, sus0, st, img, vi, sb0, lim, lo, lr⟩ t _ _ ⟨hargs, h1, h2, h3⟩ ⟨ha1, ha2, ha3, ha4⟩ _
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    obtain ⟨g1, ⟨g2, gm⟩, g3, ⟨g4, -⟩, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hargs
    refine ⟨⟨src0, old, vi.2, st, img, vi.1, sb0, lim, lo, lr⟩, SepProp.emp, ?_, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, gm⟩,
      ⟨ha1, ha2, ha3, ?_⟩, ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [SepProp.sepConj_emp]
      exact entails_refl _
    · show WrOK _ (4 * vi.2.length)
      rw [gm.len]
      exact ha4
    · intro s
      rw [SepProp.sepConj_emp]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun sus' => pure_elim fun hφ => ?_
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, -⟩ := hφ
      have hl : img'.limit = img.limit := by
        rcases Nat.lt_or_ge t.noMem.regs.rdi.toBitVec.toNat sb0 with hlo | hhi
        · rw [p2.limit, g1.limit, (p1.1 hlo).2]
        · exact limit_of_ext g1 p2 (p1.2 hhi).ext
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (vi', sus') ?_))
      exact Entails.pure_right ⟨p1, p2, ⟨p3, by rw [hl]; exact p13⟩, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ (entails_refl _)
  exact key x R ra t hcall ⟨hargs, hs, hb, eq_of_heq hsc⟩ hacc hstk


end ConLecheX86.F2.Prove.Cap16
