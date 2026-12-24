import ConLecheX86.F2.Prove.Walk.CtxGnStep
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Mech.CallRoom
import X86WP.Stack

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)
open ConLecheX86.F2.Prove.Walk

theorem grant8 (r : BitVec 64) {d : Nat} (h : 8 ≤ d) (hd : d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 d) d = memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (d - 8)) (d - 8) := region_top_split (n := 8) h hd

theorem off_off (r : BitVec 64) (a b : Nat) : r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem grantK (r : BitVec 64) {d : Nat} (k : Nat) (h : k + 8 ≤ d) (hd : d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 k - BitVec.ofNat 64 (d - k)) (d - k) =
      memRegion (r - BitVec.ofNat 64 (k + 8)) 8 ∗ memRegion (r - BitVec.ofNat 64 (k + 8) - BitVec.ofNat 64 (d - (k + 8))) (d - (k + 8)) := by
  rw [region_top_split (n := 8) (r := r - BitVec.ofNat 64 k) (d := d - k) (by lia) (by lia), off_off r k 8, show d - k - 8 = d - (k + 8) by lia]

theorem word_bytes {a b : BitVec 64} {w : BitVec 64} (h : a = b) : (a ↦₆₄ w) ⊢ memRegion b 8 := h ▸ pointsTo64_memRegion _ _

theorem grant3 (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) := by
  rw [grant8 r (by lia) hd]
  refine congrArg _ ((grantK r 8 (by lia) hd).trans (congrArg _ ((grantK r 16 (by lia) hd).trans (congrArg _ (grantK r 24 (by lia) hd)))))

theorem grant5 (r : BitVec 64) {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  rw [grant8 r (by lia) hd]
  refine congrArg _ ((grantK r 8 (by lia) hd).trans (congrArg _ ((grantK r 16 (by lia) hd).trans (congrArg _ ((grantK r 24 (by lia) hd).trans (congrArg _
    ((grantK r 32 (by lia) hd).trans (congrArg _ (grantK r 40 (by lia) hd)))))))))

section
variable {C G A1 A2 A3 A4 A5 M1 M2 M3 M4 M5 M6 N S R : SepProp}

theorem order3 (hc : C ⊢ M4) (h1 : A1 ⊢ M1) (h2 : A2 ⊢ M2) (h3 : A3 ⊢ M3) : C ∗ G ∗ (S ∗ A1 ∗ A2 ∗ A3 ∗ R) ⊢ S ∗ (M1 ∗ M2 ∗ M3 ∗ M4 ∗ G) ∗ R := by
  refine entails_trans (sepConj_mono hc (sepConj_mono_right (sepConj_mono_right (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono_left h3)))))) (Entails.of_eq ?_)
  ac_rfl

theorem order3' (hc : C ⊢ M4) (h1 : A1 ⊢ M1) (h2 : A2 ⊢ M2) (h3 : A3 ⊢ M3) : C ∗ G ∗ (A3 ∗ A2 ∗ A1 ∗ S ∗ R) ⊢ S ∗ (M1 ∗ M2 ∗ M3 ∗ M4 ∗ G) ∗ R :=
  entails_trans (Entails.of_eq (by ac_rfl)) (order3 (S := S) (G := G) (R := R) hc h1 h2 h3)

theorem order5 (hc : C ⊢ M6) (h1 : A1 ⊢ M1) (h2 : A2 ⊢ M2) (h3 : A3 ⊢ M3) (h4 : A4 ⊢ M4) (h5 : A5 ⊢ M5) :
    C ∗ G ∗ (S ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ R) ⊢ S ∗ (M1 ∗ M2 ∗ M3 ∗ M4 ∗ M5 ∗ M6 ∗ G) ∗ R := by
  refine entails_trans (sepConj_mono hc (sepConj_mono_right (sepConj_mono_right (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 (sepConj_mono_left h5)))))))) (Entails.of_eq ?_)
  ac_rfl

theorem order5' (hc : C ⊢ M6) (h1 : A1 ⊢ M1) (h2 : A2 ⊢ M2) (h3 : A3 ⊢ M3) (h4 : A4 ⊢ M4) (h5 : A5 ⊢ M5) :
    C ∗ G ∗ (A5 ∗ A4 ∗ A3 ∗ S ∗ A1 ∗ A2 ∗ R) ⊢ S ∗ (M1 ∗ M2 ∗ M3 ∗ M4 ∗ M5 ∗ M6 ∗ G) ∗ R :=
  entails_trans (Entails.of_eq (by ac_rfl)) (order5 (S := S) (G := G) (R := R) hc h1 h2 h3 h4 h5)
end

section
variable {r p0 p1 p2 p3 p4 p5 c : BitVec 64} {dd : Nat} {v w1 w2 w3 w4 w5 ra : BitVec 64} {R : SepProp}

theorem bytes3 (h : 32 ≤ dd) (hd : dd < 2 ^ 64) (h0 : p0 = r) (h1 : p1 = r - 8#64) (h2 : p2 = r - 16#64) (h3 : p3 = r - 24#64) (hc : c = r - 32#64) :
    (c ↦₆₄ v) ∗ memRegion (c - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ ((p0 ↦₆₄ ra) ∗ (p1 ↦₆₄ w1) ∗ (p2 ↦₆₄ w2) ∗ (p3 ↦₆₄ w3) ∗ R) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ R := by
  rw [grant3 r h hd, h0, hc]
  exact order3 (word_bytes rfl) (word_bytes h1) (word_bytes h2) (word_bytes h3)

theorem bytes3' (h : 32 ≤ dd) (hd : dd < 2 ^ 64) (h0 : p0 = r) (h1 : p1 = r - 8#64) (h2 : p2 = r - 16#64) (h3 : p3 = r - 24#64) (hc : c = r - 32#64) :
    (c ↦₆₄ v) ∗ memRegion (c - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ ((p3 ↦₆₄ w3) ∗ (p2 ↦₆₄ w2) ∗ (p1 ↦₆₄ w1) ∗ (p0 ↦₆₄ ra) ∗ R) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ R := by
  rw [grant3 r h hd, h0, hc]
  exact order3' (word_bytes rfl) (word_bytes h1) (word_bytes h2) (word_bytes h3)

theorem bytes5 (h : 48 ≤ dd) (hd : dd < 2 ^ 64) (h0 : p0 = r) (h1 : p1 = r - 8#64) (h2 : p2 = r - 16#64) (h3 : p3 = r - 24#64) (h4 : p4 = r - 32#64) (h5 : p5 = r - 40#64)
    (hc : c = r - 48#64) :
    (c ↦₆₄ v) ∗ memRegion (c - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗ ((p0 ↦₆₄ ra) ∗ (p1 ↦₆₄ w1) ∗ (p2 ↦₆₄ w2) ∗ (p3 ↦₆₄ w3) ∗ (p4 ↦₆₄ w4) ∗ (p5 ↦₆₄ w5) ∗ R) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ R := by
  rw [grant5 r h hd, h0, hc]
  exact order5 (word_bytes rfl) (word_bytes h1) (word_bytes h2) (word_bytes h3) (word_bytes h4) (word_bytes h5)

theorem bytes5' (h : 48 ≤ dd) (hd : dd < 2 ^ 64) (h0 : p0 = r) (h1 : p1 = r - 8#64) (h2 : p2 = r - 16#64) (h3 : p3 = r - 24#64) (h4 : p4 = r - 32#64) (h5 : p5 = r - 40#64)
    (hc : c = r - 48#64) :
    (c ↦₆₄ v) ∗ memRegion (c - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗ ((p5 ↦₆₄ w5) ∗ (p4 ↦₆₄ w4) ∗ (p3 ↦₆₄ w3) ∗ (p0 ↦₆₄ ra) ∗ (p1 ↦₆₄ w1) ∗ (p2 ↦₆₄ w2) ∗ R) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ R := by
  rw [grant5 r h hd, h0, hc]
  exact order5' (word_bytes rfl) (word_bytes h1) (word_bytes h2) (word_bytes h3) (word_bytes h4) (word_bytes h5)

end

variable [XHost]

theorem GnBack.up {V : Tables2} {d dd : Nat} {x : GnArgs V} {ls : LS V} {F R : SepProp} {ra ra' : Int64} {t t' : MachineData} {st : MachineState} (h : GnBack d (GnArgs.sub x ls) F ra' t' st)
    (hls : LS.OK x t.regs.r14.toBitVec ls) (h13 : t'.regs.r13 = t.regs.r13) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15)
    (hb : ∀ st1, ClBack x.d x.vs (hOf t') (cOf t') ls.st st1 → ClBack x.d x.vs (hOf t) (cOf t) x.st st1)
    (hF : (t'.regs.rsp.toBitVec ↦₆₄ ra'.toBitVec) ∗ memRegion (t'.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ F ⊢
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ R) : GnBack dd x R ra t st := by
  obtain ⟨g1, g2, g3, g4, g5, -, ls', hok, hcl, hm⟩ := h
  rw [h14] at hok
  refine ⟨g1, g2.trans h13, g3.trans h14, g4.trans h15, g5, Kept.intro, ls', ⟨hok.img, hok.vok, hok.vacc, grow_tr hls.grow hok.grow, hls.ext.trans hok.ext, hok.len, hok.memo, hok.stamps,
    fun k hk hne => (hls.live k hk hne).trans (hok.live k hk hne), hok.ptop.trans hls.ptop, hok.plc⟩, hb _ hcl, Satisfies.mono ?_ hm⟩
  have e : LSCells (GnArgs.sub x ls) t' ls' = LSCells x t ls' := by simp only [LSCells, GnArgs.sub, h14, h15]
  unfold BackMem
  rw [e]
  generalize LSCells x t ls' = C
  generalize memRegion (t'.regs.rsp.toBitVec - BitVec.ofNat 64 d) d = B at hF ⊢
  generalize memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd = B' at hF ⊢
  generalize (t'.regs.rsp.toBitVec ↦₆₄ ra'.toBitVec) = A at hF ⊢
  generalize (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) = A' at hF ⊢
  have e1 : A ∗ B ∗ (C ∗ F) = C ∗ (A ∗ B ∗ F) := by ac_rfl
  have e2 : C ∗ (A' ∗ B' ∗ R) = A' ∗ B' ∗ (C ∗ R) := by ac_rfl
  rw [e1, ← e2]
  exact sepConj_mono_right hF

theorem wpS_callGn {V : Tables2} {mk : Nat} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {d : Nat} (hc : Whole.MeetsW (ctxGnC V mk d) (GnBack d) d e) {x : GnArgs V} {F : SepProp} (hd : 8 + d < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ ((ctxGnC V mk d).pre x (callEntry s 0).noMem ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : (ctxGnC V mk d).args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, (ctxGnC V mk d).res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ ((ctxGnC V mk d).post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), (ctxGnC V mk d).ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), GnBack d x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : (ctxGnC V mk d).acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hz : 8 + d - 8 - d = 0 := by lia
  have hcarve := room_carve (s.regs.get64 .rsp) (d := d) (D := 8 + d) (Nat.le_refl _) hd
  rw [hz, memRegion_zero, sepConj_emp] at hcarve
  refine Whole.wpS_callW (x := x) (F := F) (D := 8 + d) htgt hc (Nat.le_refl _) hd ?_ hal hdf hargs (fun s' hr => ?_) hend (fun m ra st hX => hway m ra st ?_) hacc hstk
  · rw [hcarve, sepConj_assoc]; exact hmem
  · rw [hcarve, sepConj_assoc]; exact hret s' hr
  · rw [hz, memRegion_zero, emp_sepConj] at hX; exact hX

end ConLecheX86.F2.Prove.Walk.CtxGn
