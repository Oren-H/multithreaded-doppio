import ConLecheX86.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F11.TierCall
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Lend
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

open ConLecheX86.Prove.F11.G4.P5.Lend (wpS_pre knotWords_noRO)

/-- **The lending call rule.** -/
theorem wpS_callK_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F N Own Lent : SepProp} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ (P' : SepProp) mm, SepProp.Satisfies P' mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmC V sig m n).Meets 0 f) (y : KArgs V β)
    (hl : Lends Own Lent) (hlx : sig.xcells y.a = Lent)
    (hno : ∀ x, SepProp.NoRO (KCells V y.S y.B x)) (hN : SepProp.NoRO N)
    (hmem : P ⊢ (Own ∗ (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N)) ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies ((Own ∗ (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N)) ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_pre hmem ?_
  intro m0 hm0
  obtain ⟨R'', h1, h2, h3⟩ := X86WP.Heap.Lend.core hl hm0
  refine wpS_callK V (htgt _) hc y (F := N ∗ R'') ?_ h14 h15 hregs hrep hn htop hlo hneed hacc hxacc harea
    hal hdf ?_ ?_ m0 h1
  · simp only [ConLecheX86.F2.Prove.F7.KAt, hlx]
    xent
  · intro s' v σ' x' φ' hmv hres hrep' hgeo hext hφ hext_pk m hm
    refine hret s' v σ' x' φ' hmv hres hrep' hgeo hext hφ hext_pk m ?_
    refine h3 m _ (SepProp.NoRO.sepConj (hno x') (SepProp.NoRO.sepConj (knotWords_noRO _ _ _ _)
      (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) hN))) ?_
    simp only [ConLecheX86.F2.Prove.F7.KAt, hlx] at hm
    have hm' : m ⊨ Lent ∗ ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N) ∗ R'') :=
      SepProp.Satisfies.mono (by xent) hm
    exact SepProp.Satisfies.drop_left hm'
  · intro ra a' s' hg hm
    refine hend ra a' s' hg ?_
    have hm' : s'.dmem ⊨ (SepProp.anyHeap ∗ N) ∗ R'' := SepProp.Satisfies.mono (by xent) hm
    exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) (h2 _ _ hm')

omit [XHost] in
theorem ibRoom_noRO (S b t l : BitVec 64) : SepProp.NoRO (IbRoom S b t l) := by
  simp only [IbRoom]
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.memRegion _ _)))

/-- **The lending call rule of the F11 form**: the callee's `xcells` is `Lent`,
lent by `Own`; its `out` is `NoRO` (the default `memRegion rt (rt' - rt)` is). -/
theorem wpS_callI_lend (T : TierI) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F N Own Lent : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    (htgt : ∀ (P' : SepProp) mm, SepProp.Satisfies P' mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibC T sig m).Meets 0 f) (y : IArgs T β)
    (hl : Lends Own Lent) (hlx : sig.xcells y.a = Lent)
    (hno : ∀ x, SepProp.NoRO (KCells T.V y.S y.B x)) (hN : SepProp.NoRO N)
    (hout : ∀ v s' rt', SepProp.NoRO (sig.out y.a v s' y.rt rt'))
    (hmem : P ⊢ (Own ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N)) ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies ((Own ∗ (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗
          IbRoom y.S y.rb rt' y.rl ∗ sig.out y.a v (afterCall s s').noMem y.rt rt' ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N)) ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_pre hmem ?_
  intro m0 hm0
  obtain ⟨R'', h1, h2, h3⟩ := X86WP.Heap.Lend.core hl hm0
  refine wpS_callI T (htgt _) hc y (F := N ∗ R'') ?_ h14 h15 hregs hrep htop hlo hneed hroom hacc hracc hxacc
    harea hal hdf ?_ ?_ m0 h1
  · simp only [IAt, hlx]
    xent
  · intro s' v σ' x' φ' rt' hmv hres hrep' hgeo hka hext hφ hext_pk hrt hroom' m hm
    refine hret s' v σ' x' φ' rt' hmv hres hrep' hgeo hka hext hφ hext_pk hrt hroom' m ?_
    refine h3 m _ (SepProp.NoRO.sepConj (hno x') (SepProp.NoRO.sepConj (knotWords_noRO _ _ _ _)
      (SepProp.NoRO.sepConj (ibRoom_noRO _ _ _ _) (SepProp.NoRO.sepConj (hout _ _ _)
      (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) hN))))) ?_
    simp only [IAt, hlx] at hm
    have hm' : m ⊨ Lent ∗ ((KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗ IbRoom y.S y.rb rt' y.rl ∗
        sig.out y.a v (afterCall s s').noMem y.rt rt' ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ N) ∗ R'') :=
      SepProp.Satisfies.mono (by xent) hm
    exact SepProp.Satisfies.drop_left hm'
  · intro ra a' s' hg hm
    refine hend ra a' s' hg ?_
    have hm' : s'.dmem ⊨ (SepProp.anyHeap ∗ N) ∗ R'' := SepProp.Satisfies.mono (by xent) hm
    exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) (h2 _ _ hm')

omit [XHost] in
/-- The x86 side's u32 list split at a prefix. -/
theorem words32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a (xs ++ ys) = X86WP.Heap.pointsToWords32 a xs ∗
      X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  induction xs generalizing a with
  | nil => simp [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, X86WP.Heap.pointsToWords32_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [ConLecheX86.Prove.Store.addr4_succ]

/-! ## Owned cells as regions -/

omit [XHost] in
theorem pts32_mr (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

omit [XHost] in
theorem words32_mr : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_mr a v)
      (words32_mr vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
/-- Two adjacent owned regions given by their ends: `[a, b) ∗ [b, c) = [a, c)`. -/
theorem mr_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split a _ _ (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64)]
  omega

omit [XHost] in
/-- A 56-byte frame of five words, two u32 cells and two 4-byte gaps (the layout of `ib_class_gen_rec_ty`'s frame:
`[r+48..r+16]` saved words, `[r+8]` / `[r]` u32 cells with their high halves free) is the region `[r, r+56)`. -/
theorem frame56_mr (r : BitVec 64) (hr : r.toNat + 56 ≤ 2 ^ 64) (v48 v40 v32 v24 v16 : BitVec 64)
    (w8 w0 : BitVec 32) :
    (r + 48#64) ↦₆₄ v48 ∗ (r + 40#64) ↦₆₄ v40 ∗ (r + 32#64) ↦₆₄ v32 ∗ (r + 24#64) ↦₆₄ v24 ∗
      (r + 16#64) ↦₆₄ v16 ∗ (r + 8#64) ↦₃₂ w8 ∗ memRegion (r + 12#64) 4 ∗ r ↦₃₂ w0 ∗ memRegion (r + 4#64) 4 ⊢
      memRegion r 56 := by
  have e : memRegion r 56 = memRegion r 4 ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 4 ∗
      memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗
      memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8 := by
    rw [show (56 : Nat) = 4 + 52 from rfl, memRegion_split r 4 52 (by omega),
      show (52 : Nat) = 4 + 48 from rfl, memRegion_split _ 4 48 (by omega),
      show (48 : Nat) = 4 + 44 from rfl, memRegion_split _ 4 44 (by omega),
      show (44 : Nat) = 4 + 40 from rfl, memRegion_split _ 4 40 (by omega),
      show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by omega),
      show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by omega),
      show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by omega),
      show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by omega)]
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
  rw [e]
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pts32_mr _ _) (sepConj_mono_right
    (sepConj_mono_left (pts32_mr _ _))))))))) ?_
  xent

omit [XHost] in
/-- The room given back: `[art, bs)` (a list and `J`), the buffer `[bs, grt)` (the words and the rest),
`[grt, rt1)`, `[rt1, rt4)` are `[art, rt4)`. -/
theorem room4_mr {art bs grt rt1 rt4 : BitVec 64} {nb : Nat} (ws : List (BitVec 32)) {Lst J : SepProp}
    (hJ : Lst ∗ J ⊢ memRegion art (bs.toNat - art.toNat)) (hkn : 4 * ws.length ≤ nb)
    (hgrt : grt.toNat = bs.toNat + nb) (h1 : art.toNat ≤ bs.toNat) (h2 : grt.toNat ≤ rt1.toNat)
    (h3 : rt1.toNat ≤ rt4.toNat) :
    Lst ∗ J ∗ X86WP.Heap.pointsToWords32 bs ws ∗ memRegion (bs + BitVec.ofNat 64 (4 * ws.length)) (nb - 4 * ws.length) ∗
      memRegion grt (rt1.toNat - grt.toNat) ∗ memRegion rt1 (rt4.toNat - rt1.toNat) ⊢
      memRegion art (rt4.toNat - art.toNat) := by
  have hg := grt.isLt
  have hbuf : memRegion bs (4 * ws.length) ∗ memRegion (bs + BitVec.ofNat 64 (4 * ws.length)) (nb - 4 * ws.length) =
      memRegion bs (grt.toNat - bs.toNat) := by
    rw [← memRegion_split bs _ _ (by omega), show 4 * ws.length + (nb - 4 * ws.length) = grt.toNat - bs.toNat by omega]
  rw [← sepConj_assoc]
  refine SepProp.entails_trans (sepConj_mono hJ (sepConj_mono_left (words32_mr ws bs (by omega)))) ?_
  rw [← sepConj_assoc (memRegion bs _), hbuf, ← sepConj_assoc (memRegion bs _), mr_join (by omega) h2,
    mr_join (by omega) h3, mr_join h1 (by omega)]
  exact SepProp.entails_refl _

end ConLecheX86.F2.Prove.F11.G4.P5.Lend
