import ConLecheX86.F2.Compose.HostT
import ConLecheX86.F2.Compose.SketchC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock ImageSet)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Compose.PinsM

namespace ConLecheX86.F2.Compose.HostT2

/-! ## 0. Access facts at an offset of `W'` -/

section Off
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **`WrOK (Wof a + off) n` at every host of the fold's shape, for `off + n ≤ Lof a`**. -/
theorem wrOK_wof_off {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {off n : Nat} (hn : off + n ≤ Lof a) :
    @WrOK X (Wof a + BitVec.ofNat 64 off) n := by
  apply wrOK_of_in hX
  intro j hj
  have e : ((Wof a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = ((Wof a).toNat + (off + j)) % 2 ^ 64 := by
    rw [toNat_add_ofNat, Nat.mod_add_mod, Nat.add_assoc]
  rw [e]
  exact inBlock_wof a (by omega)

/-- The same for `RdOK`. -/
theorem rdOK_wof_off {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {off n : Nat} (hn : off + n ≤ Lof a) :
    @RdOK X (Wof a + BitVec.ofNat 64 off) n := by
  apply rdOK_of_in hX
  intro j hj
  have e : ((Wof a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = ((Wof a).toNat + (off + j)) % 2 ^ 64 := by
    rw [toNat_add_ofNat, Nat.mod_add_mod, Nat.add_assoc]
  rw [e]
  exact Or.inl (inBlock_wof a (by omega))

end Off

theorem pinArea_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    ConLecheX86.F2.Model.Layout.W_PN + 8388608 ≤ Lof a := by
  have h : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  exact Nat.le_trans (by decide) h

/-- **`WrOK o.W 8388608` transfers at `ERec2`**: with the pin area at `W' + W_PN`, every host of the
fold's shape writes it. -/
theorem pinArea_wrOK [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {X : XHost}
    (hX : FoldHostOK X code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {W : BitVec 64}
    (hW : W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) : @WrOK X W 8388608 := by
  rw [hW]
  exact wrOK_wof_off hX (pinArea_bound hok)

/-! ## 2. The limb bound -/

theorem limb_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    (mapAtOf a).M.limb + (mapAtOf a).M.cLimb ≤ Lof a := by
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hin : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).limb,
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cLimb) ∈
      ConLecheX86.F2.Prove.F0.LayoutMap.areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    apply List.mem_append_left
    simp [ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas]
  have h1 := hM.inside _ hin
  have h2 := hM.endB_le
  simp only at h1
  omega

theorem limb_wrOK [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {X : XHost}
    (hX : FoldHostOK X code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    @WrOK X (ConLecheX86.Prove.View.WholeM.limbW (mapAtOf a).M.toLMap (Wof a)) (mapAtOf a).M.cLimb :=
  wrOK_wof_off hX (limb_bound hok)

/-! ## 3. The pins' and the cap's access facts, ENV, the store and its tables -/

/-- Read-write bytes at `p + k`: the bytes `k .. k + |bs| - 1`. -/
theorem coversAt_bytes (p : BitVec 64) : ∀ (bs : List (BitVec 8)) (k : Nat),
    CoversAt ((p + BitVec.ofNat 64 k) ↦ₛ bs) p (fun j => k ≤ j ∧ j < k + bs.length)
  | [], _ => by
    intro _ _ j ⟨h1, h2⟩
    simp at h2
    omega
  | b :: bs, k => by
    have e0 : ((p + BitVec.ofNat 64 k) ↦ₛ (b :: bs)) =
        (((p + BitVec.ofNat 64 k) ↦₈ b) ∗ ((p + BitVec.ofNat 64 k + 1#64) ↦ₛ bs)) := rfl
    rw [e0, add_ofNat_assoc p k 1]
    refine coversAt_mono ?_ (coversAt_sep (coversAt_pointsTo8 (p := p) (k := k) rfl b) (coversAt_bytes p bs (k + 1)))
    intro j ⟨h1, h2⟩
    simp only [List.length_cons] at h2
    omega

theorem coversAt_bytes_base (q : BitVec 64) (bs : List (BitVec 8)) :
    CoversAt (q ↦ₛ bs) q (fun j => j < bs.length) := by
  have h := coversAt_bytes q bs 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h

theorem coversAt_words32_base (q : BitVec 64) (vs : List (BitVec 32)) :
    CoversAt (q ↦₃₂* vs) q (fun j => j < 4 * vs.length) := by
  have h := coversAt_words32 q vs 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h

theorem bitsOf_length (b : ByteArray) : (ConLecheX86.Prove.Pins.bitsOf b).length = b.size := by
  show (b.data.toList.map UInt8.toBitVec).length = b.data.size
  rw [List.length_map, Array.length_toList]

/-- The store's own `↦₃₂*` is the rule library's. -/
theorem store_words32_eq : ∀ (q : BitVec 64) (vs : List (BitVec 32)),
    ConLecheX86.Prove.Store.pointsToWords32 q vs = X86WP.Heap.pointsToWords32 q vs
  | _, [] => rfl
  | q, v :: vs => by
    show ((q ↦₃₂ v) ∗ ConLecheX86.Prove.Store.pointsToWords32 (q + 4#64) vs) = X86WP.Heap.pointsToWords32 q (v :: vs)
    rw [store_words32_eq (q + 4#64) vs, X86WP.Heap.pointsToWords32_cons]

theorem coversAt_store_words32_base (q : BitVec 64) (vs : List (BitVec 32)) :
    CoversAt (ConLecheX86.Prove.Store.pointsToWords32 q vs) q (fun j => j < 4 * vs.length) := by
  rw [store_words32_eq]
  exact coversAt_words32_base q vs

/-- A region of read-write bytes. -/
theorem coversAt_memRegion_base (q : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) :
    CoversAt (memRegion q n) q (fun j => j < n) := by
  rintro h ⟨f, rfl⟩ j hj
  have hj' : j < n := hj
  refine ⟨f (q + BitVec.ofNat 64 j), ?_⟩
  have e : (q + BitVec.ofNat 64 j - q).toNat < n := by
    have h1 : q + BitVec.ofNat 64 j - q = BitVec.ofNat 64 j := by bv_omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj'
  show (if InRegion q n (q + BitVec.ofNat 64 j) then some (HeapCell.rw (f (q + BitVec.ofNat 64 j))) else none) = _
  exact ite_eq_left e

theorem coversAt_pointsTo64_base (q v : BitVec 64) : CoversAt (q ↦₆₄ v) q (fun j => j < 8) := by
  have h := coversAt_pointsTo64 q 0 v
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h

/-- **The block search** (a tactic): a goal `CoversAt P p (fun j => j < n)` is closed by walking `P`'s `∗` left
and right to the block of cells at `p` whose length is `n` (64-bit words, 32-bit words of either library, bytes,
one 64-bit cell). -/
syntax "covers_rw" : tactic
macro_rules
  | `(tactic| covers_rw) => `(tactic| first
      | with_reducible exact coversAt_words64_base _ _
      | with_reducible exact coversAt_words32_base _ _
      | with_reducible exact coversAt_store_words32_base _ _
      | with_reducible exact coversAt_bytes_base _ _
      | with_reducible exact coversAt_pointsTo64_base _ _
      | (with_reducible refine coversAt_sep_left ?_); covers_rw
      | (with_reducible refine coversAt_sep_right ?_); covers_rw)

theorem state_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) : 4096 ≤ Lof a := by
  have h : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  exact Nat.le_trans (by decide) h

set_option maxRecDepth 100000 in
theorem clsBytes_length : ConLecheX86.Prove.F1.PsStr.clsBytes.length = 512 := by rfl

set_option maxRecDepth 100000 in
theorem tabs_length :
    ConLecheX86.Prove.Pins.Tabs.dumpLits.length = 205 ∧ ConLecheX86.Prove.Pins.Tabs.opHoff.length = 22 ∧
      ConLecheX86.Prove.Pins.Tabs.opHlen.length = 11 ∧ ConLecheX86.Prove.Pins.Tabs.opField.length = 11 ∧
      ConLecheX86.Prove.Pins.Tabs.opLits.length = 407 ∧ ConLecheX86.Prove.Pins.Tabs.blobLits.length = 27 ∧
      ConLecheX86.Prove.Pins.Tabs.idnameCls.length = 256 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- **The pins' part's memory is the same at two hosts with one program and layout**: it reads the host
only through the labels of `PinTabs` and `clsAddr`. -/
theorem pinsMem_eq {X1 X2 : XHost} (hT : X1.toHost = X2.toHost) (S : BitVec 64)
    {L2 : ConLecheX86.Model.Lim2} (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (o : ConLecheX86.Compose.OuterPins.C16.PinsG) :
    @ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X1 _ S σ o = @ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o := by
  unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
    ConLecheX86.Prove.PinsC16.PinTabs ConLecheX86.Prove.F1.PsStr.clsAddr
  rw [hT]

noncomputable abbrev JRec2 [XHost] (Ti : CallArgs → SepProp) (a : CallArgs) : SepProp :=
  ConLecheX86.F2.Entries.JunctionF2 (fun a => MMi a) ERec2 ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK Ti
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.top ConLecheX86.F2.Prove.F9.ClCheck.ELM.B
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a

section Items
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **Item 17: the pins' part's access facts `PinsAccP` transfer** from a supported heap that holds the
part's memory `PinsMem`, at `ElOK a`, when the pin area is at `W' + W_PN` (the conjunct `ERec2` adds) and the part's
pure facts hold at `X1` (for `sbuf.length = cap`, `DumpOK`). -/
theorem pinsAccP_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S : BitVec 64}
    {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {o : ConLecheX86.Compose.OuterPins.C16.PinsG}
    (hW : o.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hP : @ConLecheX86.F2.Compose.OuterPins.C16.PinsPure X1 _ σ o) {h : Heap}
    (hM : (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X1 _ S σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    @ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP X2 _ σ o := by
  have hM2 : (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o).holds h := by
    rw [← pinsMem_eq (toHost_eq hX1 hX2)]; exact hM
  have hsb : o.g.sbuf.length = o.g.cap := hP.2.2.2.1.2.2.1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := tabs_length
  refine ⟨?_, pinArea_wrOK hX2 hok hW, ?_, ?_, ?_⟩
  · have hc : CoversAnyAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o) o.p
        (fun j => j < (ConLecheX86.Prove.Pins.bitsOf σ.pst.buf).length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem
      exact coversAnyAt_sep_right (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _))
    have := rdOK_of_coversAnyAt hX2 hM2 hs hc
    rwa [bitsOf_length] at this
  · have hc : CoversAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o) o.g.sbase
        (fun j => j < o.g.sbuf.length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
      exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
        (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
          (coversAt_sep_left (coversAt_bytes_base _ _))))))))))
    have := wrOK_of_coversAt hX2 hM2 hs hc
    rwa [hsb] at this
  · have hc : CoversAnyAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o)
        (@ConLecheX86.Prove.F1.PsStr.clsAddr X2) (fun j => j < ConLecheX86.Prove.F1.PsStr.clsBytes.length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
          (coversAnyAt_sep_right (coversAnyAt_sep_right
            (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _)))))))))))
    have := rdOK_of_coversAnyAt hX2 hM2 hs hc
    rwa [clsBytes_length] at this
  · have base : ∀ {q : BitVec 64} {n : Nat}, CoversAnyAt (@ConLecheX86.Prove.PinsC16.PinTabs X2) q (fun j => j < n) →
        @RdOK X2 q n := by
      intro q n hc
      refine rdOK_of_coversAnyAt hX2 hM2 hs ?_
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
          (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right hc))))))))))
    unfold ConLecheX86.Prove.PinsC16.PinTabsAcc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← l1]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _)
    · rw [← l2]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _))
    · rw [← l3]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _)))
    · rw [← l4]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _))))
    · rw [← l5]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _)))))
    · rw [← l6]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_right (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _))))))
    · rw [← l7]; apply base; unfold ConLecheX86.Prove.PinsC16.PinTabs
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_bytesRO_base _ _))))))

/-- **Item 12: ENV's access facts transfer** from a supported heap that holds `EnvCellsR S e`. -/
theorem envAcc_transfer (X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a) {S : BitVec 64}
    {e : ConLecheX86.Prove.Env.EnvImg} {h : Heap} (hC : (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S e).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    @ConLecheX86.Prove.Env.EnvAcc X2 e := by
  unfold ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR at hC
  refine ⟨wrOK_of_coversAt hX2 hC hs ?_, wrOK_of_coversAt hX2 hC hs ?_, wrOK_of_coversAt hX2 hC hs ?_,
    wrOK_of_coversAt hX2 hC hs ?_⟩
  · exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_left (coversAt_words64_base _ _))))))))
  · exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_left (coversAt_words64_base _ _)))))))))
  · exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
        (coversAt_sep_left (coversAt_words64_base _ _))))))))))
  · exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
        (coversAt_words64_base _ _))))))))))

theorem storeAcc_transfer (X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a) (h4096 : 4096 ≤ Lof a)
    {B : BitVec 64} {img : ConLecheX86.Prove.Store.StoreImg2} {h : Heap}
    (hC : (ConLecheX86.Prove.Store.StoreCells2 B (Wof a) img).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (l1 : img.tapp.slots.length = img.tapp.n) (l2 : img.tlam.slots.length = img.tlam.n)
    (l3 : img.tpi.slots.length = img.tpi.n) :
    @ConLecheX86.Prove.Store.StoreAcc2 X2 B (Wof a) img := by
  unfold ConLecheX86.Prove.Store.StoreCells2 ConLecheX86.Prove.Store.HotCellsApp2
    ConLecheX86.Prove.Store.HotCellsLam2 ConLecheX86.Prove.Store.HotCellsPi2
    ConLecheX86.Prove.Store.HotCells at hC
  refine ⟨wrOK_wof hX2 h4096, wrOK_of_coversAt hX2 hC hs (by covers_rw), ?_, ?_, ?_⟩
  · rw [← l1]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)
  · rw [← l2]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)
  · rw [← l3]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)

/-- **Item 11: the store tables' access facts (`wT.acc`, BVAR and T_GEN) transfer** from a supported
heap that holds the tables' cells, with their lengths. -/
theorem storeTAcc_transfer (X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a) {S : BitVec 64}
    {i : ConLecheX86.Prove.Store.StoreTImg} {h : Heap}
    (hC : (ConLecheX86.Prove.Store.BvarCells S i.bv ∗ ConLecheX86.Prove.Store.GenCells S i.gen).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (lb : i.bv.slots.length = 65536) (lg : i.gen.slots.length = i.gen.n) :
    (@ConLecheX86.Prove.Store.storeT2 X2).acc S i := by
  show @ConLecheX86.Prove.Store.BvarAcc X2 i.bv ∧ @ConLecheX86.Prove.Store.GenAcc X2 i.gen
  unfold ConLecheX86.Prove.Store.BvarCells ConLecheX86.Prove.Store.GenCells at hC
  refine ⟨?_, ?_⟩
  · show @WrOK X2 i.bv.base (4 * 65536)
    rw [← lb]
    exact wrOK_of_coversAt hX2 hC hs (coversAt_sep_left (coversAt_sep_right (coversAt_store_words32_base _ _)))
  · show @WrOK X2 i.gen.base (8 * i.gen.n)
    rw [← lg]
    exact wrOK_of_coversAt hX2 hC hs (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_words64_base _ _)))))))

theorem keptAccW_transfer (X1 X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    {h : Heap}
    (hC : (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (mapAtOf a).M (Wof a) B k).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (hA1 : @ConLecheX86.F2.Prove.View.WholeM.keptAccW X1 (mapAtOf a).M (Wof a) B k)
    (hlbv : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (h1m : k.t1m.slots.length = k.t1m.n) (h2m : k.t2m.slots.length = k.t2m.n) :
    @ConLecheX86.F2.Prove.View.WholeM.keptAccW X2 (mapAtOf a).M (Wof a) B k := by
  obtain ⟨-, -, -, -, -, -, hw, -, hS, -, -, -, -, hM1⟩ := hA1
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW ConLecheX86.Prove.Kept.XCells ConLecheX86.Prove.Kept.PairCells
    ConLecheX86.Prove.Kept.LGCells ConLecheX86.Prove.Kept.LCells ConLecheX86.Prove.Kept.DCells
    ConLecheX86.Prove.F5.Read.LbvImg.cells ConLecheX86.Prove.Store.T1MCells ConLecheX86.Prove.Store.T2MCells
    ConLecheX86.Prove.Store.SideCells ConLecheX86.F2.Prove.View.irTailW ConLecheX86.F2.Prove.Kept.MemoTable.tblAll
    ConLecheX86.F2.Prove.Kept.MemoTable.tblCells ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells ConLecheX86.F2.Prove.Kept.MemoTable.tbl3Cells ConLecheX86.F2.Prove.Kept.MemoTable.tagCells ConLecheX86.F2.Prove.Kept.MemoTable.tblRest
    ConLecheX86.F2.Prove.Kept.MemoTable.frCells ConLecheX86.Hand.Kept.FrLpu.cells
    ConLecheX86.Hand.Kept.FrLpu.cells1 ConLecheX86.Hand.Kept.FrLpu.cells2
    ConLecheX86.Hand.Kept.FrLx.cells ConLecheX86.Hand.Kept.FrWsc.cells ConLecheX86.Hand.Kept.FrLlq.cells
    ConLecheX86.Hand.Kept.FrPwm.cells ConLecheX86.F2.Prove.Kept.PwmPut.PwmCells
    ConLecheX86.Hand.Kept.FrXs.cells ConLecheX86.Hand.Kept.FrXs.cntCells ConLecheX86.Hand.Kept.FrXs.stkCells at hC
  refine ⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw),
    wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw),
    wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw), hw,
    limb_wrOK hX2 hok, hS, wrOK_of_coversAt hX2 hC hs (by covers_rw), ⟨rdOK_of_coversAt hX2 hC hs ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · covers_rw
  · rw [show ConLecheX86.Prove.F5.Read.lbvWords = k.lbvI.ws.length from hlbv.symm]
    exact rdOK_of_coversAt hX2 hC hs (by covers_rw)
  · rw [show ConLecheX86.Prove.F5.Read.lbvWords = k.lbvI.ws.length from hlbv.symm]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)
  · show @WrOK X2 k.t1m.base (8 * k.t1m.n)
    rw [← h1m]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)
  · show @WrOK X2 k.t2m.base (8 * k.t2m.n)
    rw [← h2m]
    exact wrOK_of_coversAt hX2 hC hs (by covers_rw)
  · have hL : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
    show (@WrOK X2 k.mem.base (8 * k.mem.ws.length) ∧ @WrOK X2 k.mem.base2 (8 * k.mem.ws2.length) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.LongAcc X2 (Wof a) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.TagAcc X2 (Wof a) k.mem) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.FrAcc X2 (Wof a) k.mem.fr
    refine ⟨⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw),
      ⟨wrOK_wof_off hX2 (off := 2490368) (n := 147456) (Nat.le_trans (by decide) hL), hM1.1.2.2.1.2⟩,
      ⟨wrOK_wof_off hX2 (off := 278921216) (n := 524288) (Nat.le_trans (by decide) hL),
        wrOK_wof_off hX2 (off := 279445504) (n := 262144) (Nat.le_trans (by decide) hL), hM1.1.2.2.2.2.2⟩⟩, ?_⟩
    show @ConLecheX86.Hand.Kept.FrLpu.Acc X2 (Wof a) k.mem.fr.lpu ∧ ConLecheX86.Hand.Kept.FrLx.Acc (Wof a) k.mem.fr.lx ∧
      @ConLecheX86.Hand.Kept.FrWsc.Acc X2 (Wof a) k.mem.fr.wsc ∧ @ConLecheX86.Hand.Kept.FrLlq.Acc X2 (Wof a) k.mem.fr.llq ∧
      @ConLecheX86.Hand.Kept.FrPwm.Acc X2 (Wof a) k.mem.fr.pwm ∧ @ConLecheX86.Hand.Kept.FrXs.Acc X2 (Wof a) k.mem.fr.xs
    exact ⟨⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw),
      wrOK_of_coversAt hX2 hC hs (by covers_rw), hM1.2.1.2.2.2.1, hM1.2.1.2.2.2.2.1,
      wrOK_of_coversAt hX2 hC hs (by covers_rw), wrOK_of_coversAt hX2 hC hs (by covers_rw),
      wrOK_of_coversAt hX2 hC hs (by covers_rw), hM1.2.1.2.2.2.2.2.2.2.2⟩,
      ⟨⟨wrOK_wof_off hX2 (off := ConLecheX86.Hand.Kept.FrLx.WIN_BASE) (n := 8 * ConLecheX86.Hand.Lx.lxWordsN)
          (Nat.le_trans (by decide) hL),
        rdOK_wof_off hX2 (off := 3632) (n := 8) (Nat.le_trans (by decide) hL)⟩, hM1.2.2.1.2⟩,
      ⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), hM1.2.2.2.1.2⟩,
      ⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), hM1.2.2.2.2.1.2⟩,
      ⟨wrOK_of_coversAt hX2 hC hs (by covers_rw), hM1.2.2.2.2.2.1.2⟩,
      ⟨⟨hM1.2.2.2.2.2.2.1.1, wrOK_of_coversAt hX2 hC hs (by
          repeat (first
            | with_reducible exact coversAt_memRegion_base _ _ (by have := k.mem.fr.xs.lim.isLt; omega)
            | with_reducible refine coversAt_sep_right ?_)), hM1.2.2.2.2.2.2.1.2.2⟩,
        wrOK_of_coversAt hX2 hC hs (by covers_rw)⟩⟩

theorem wholeAcc_transfer (X1 X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64} {w : ConLecheX86.F2.Prove.View.WholeImg}
    {fe : ConLecheX86.Model.EnvV} {σ : ConLecheX86.Model.RState} {R : SepProp} {h : Heap}
    (hC : (ConLecheX86.Prove.Store.StoreCells2 B (Wof a) w.img ∗
      (@ConLecheX86.Prove.Store.storeT2 X1).cells (Wof a) w.tv ∗
      ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a) w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (Wof a + 8192#64) w.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW (mapAtOf a).M (Wof a) B w.kept ∗ R).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (hR : @ConLecheX86.F2.Prove.View.WholeM.WholeRep X1 (mapAtOf a).M (L2At a) fe w σ)
    (hA1 : @ConLecheX86.F2.Prove.View.WholeM.WholeAcc X1 (mapAtOf a).M (Wof a) B w) :
    @ConLecheX86.F2.Prove.View.WholeM.WholeAcc X2 (mapAtOf a).M (Wof a) B w := by
  obtain ⟨h1, h2, hd1, rfl, hSt, hC2⟩ := hC
  have hs1 := supp_union_left hs
  have hs2 := supp_union_right hd1 hs
  obtain ⟨h3, h4, hd2, rfl, hTb, hC3⟩ := hC2
  have hs3 := supp_union_left hs2
  have hs4 := supp_union_right hd2 hs2
  obtain ⟨h5, h6, hd3, rfl, hEnv, hC4⟩ := hC3
  have hs5 := supp_union_left hs4
  have hs6 := supp_union_right hd3 hs4
  obtain ⟨h7, h8, hd4, rfl, -, hC5⟩ := hC4
  have hs8 := supp_union_right hd4 hs6
  obtain ⟨h9, h10, -, rfl, hK, -⟩ := hC5
  have hs9 := supp_union_left hs8
  obtain ⟨rImg, rT, -, -, rK⟩ := hR
  exact ⟨storeAcc_transfer X2 hX2 (state_bound hok) hSt hs1 rImg.tapp.len rImg.tlam.len rImg.tpi.len,
    storeTAcc_transfer X2 hX2 hTb hs3 rT.1.len rT.2.1.len, envAcc_transfer X2 hX2 hEnv hs5,
    keptAccW_transfer X1 X2 hX2 hok hK hs9 hA1.2.2.2 rK.1.lbvLen rK.1.krel.t12.side1.ok.len
      rK.1.krel.t12.side2.ok.len⟩

/-- **Item 17 as cells: the pins' part's cells transfer**, on the same heap and ghost, at `ElOK a`, with the
pin area at `W' + W_PN`: the memory by `pinsMem_eq`, the pure facts but `PinsAccP` word for word, `PinsAccP` by
`pinsAccP_transfer`. -/
theorem pinsCells_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S B : BitVec 64}
    {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {o : ConLecheX86.Compose.OuterPins.C16.PinsG}
    (hW : o.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) {h : Heap}
    (hC : (@ConLecheX86.F2.Compose.OuterPins.C16.cells X1 _ S B σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    (@ConLecheX86.F2.Compose.OuterPins.C16.cells X2 _ S B σ o).holds h := by
  obtain ⟨h5, h6, hd3, rfl, ⟨rfl, hPP⟩, hPM⟩ := hC
  have hs6 := supp_union_right hd3 hs
  have hAcc := pinsAccP_transfer X1 X2 hX1 hX2 hok hW hPP hPM hs6
  have hPM2 := hPM
  rw [pinsMem_eq (toHost_eq hX1 hX2)] at hPM2
  exact ⟨_, _, hd3, rfl,
    ⟨rfl, hPP.1, hPP.2.1, hPP.2.2.1, hPP.2.2.2.1, hPP.2.2.2.2.1, hPP.2.2.2.2.2.1, hPP.2.2.2.2.2.2.1, hAcc⟩, hPM2⟩

/-- **Item 16 as cells: the cap part's cells transfer**, on the same heap and ghost: its pure part reads
no host, and its cells are words. -/
theorem capCells_transfer (X1 X2 : XHost) (hX2 : FoldHostOK X2 code ro k0 k1 a)
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} {S B : BitVec 64} {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2}
    {g : ConLecheX86.Compose.OuterCap.CapG} {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X1 _ (@ConLecheX86.F2.Compose.OuterCap.capOuterM X1 _ M L) S B σ g).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X2 _ (@ConLecheX86.F2.Compose.OuterCap.capOuterM X2 _ M L) S B σ g).holds h := by
  obtain ⟨h7, h8, hd4, rfl, ⟨rfl, hCP⟩, hCC⟩ := hC
  exact ⟨_, _, hd4, rfl, ⟨rfl, hCP.1, hCP.2⟩, hCC⟩

theorem outCells_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {o : @ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.O X1 _ (@OutAt X1 a)}
    (hW : o.1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X1 _ (@OutAt X1 a) S B σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X2 _ (@OutAt X2 a) S B σ o).holds h := by
  obtain ⟨h1, h2, hd, rfl, hA, hCap⟩ := hC
  obtain ⟨h3, h4, hd2, rfl, hPins, hRest⟩ := hA
  have hP2 := pinsCells_transfer (B := B) X1 X2 hX1 hX2 hok hW hPins (supp_union_left (supp_union_left hs))
  have hC2 := capCells_transfer X1 X2 hX2 hCap (supp_union_right hd hs)
  exact ⟨_, _, hd, rfl, ⟨_, _, hd2, rfl, hP2, hRest⟩, hC2⟩

/-- **Items 8-17 together: the view without the ENV_TOP word, `VRW`, transfers**, on the same heap, from
the ghost `g` to `gmap g`, at `ElOK a`, with the pin area at `W' + W_PN` and `AccW` at `X1` (which `AccD` gives in
the junction). The cells are the same; the outer part by `outCells_transfer`; `PureW`'s `WholeRep` is the same,
and its `AccW → WholeAcc` holds at `X2` by `wholeAcc_transfer`. -/
theorem vrw_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {g : @ConLecheX86.F2.Prove.F9.IfaceWhole.DG X1 _ (@OutAt X1 a)}
    (hW : (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g).1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hAcc1 : @ConLecheX86.Prove.F9.IfaceWholeM.AccW X1 (mapAtOf a).M.toLMap (Wof a) B) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW X1 _ (@OutAt X1 a) (mapAtOf a).M (Wof a) B σ g).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW X2 _ (@OutAt X2 a) (mapAtOf a).M (Wof a) B σ (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
      (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g))).holds h := by
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW at hC ⊢
  have hC' := hC
  obtain ⟨h1, h2, hd1, rfl, hSt, h3, h4, hd2, rfl, hTb, h5, h6, hd3, rfl, hEnv, h7, h8, hd4, rfl, hHs,
    h9, h10, hd5, rfl, hK, h11, h12, hd6, rfl, hKn, h13, h14, hd7, rfl, hO, rfl, hPure⟩ := hC
  have hs13 := supp_union_left (supp_union_right hd6 (supp_union_right hd5
    (supp_union_right hd4 (supp_union_right hd3 (supp_union_right hd2 (supp_union_right hd1 hs))))))
  have hO2 := outCells_transfer (B := B) (σ := σ) (o := @ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g)
    X1 X2 hX1 hX2 hok hW hO hs13
  have hWA2 := wholeAcc_transfer X1 X2 hX2 hok hC' hs hPure.1 (hPure.2.1 hAcc1)
  refine ⟨_, _, hd1, rfl, hSt, _, _, hd2, rfl, hTb, _, _, hd3, rfl, hEnv, _, _, hd4, rfl, hHs,
    _, _, hd5, rfl, hK, _, _, hd6, rfl, hKn, _, _, hd7, rfl, hO2, rfl, ?_⟩
  exact ⟨hPure.1, fun _ => hWA2, hPure.2.2.1, hPure.2.2.2.1, hPure.2.2.2.2⟩

/-- **The view `VW` transfers**: the ENV_TOP word reads only the ghost's image, then `vrw_transfer`. -/
theorem vw_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {g : @ConLecheX86.F2.Prove.F9.IfaceWhole.DG X1 _ (@OutAt X1 a)}
    (hW : (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g).1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hAcc1 : @ConLecheX86.Prove.F9.IfaceWholeM.AccW X1 (mapAtOf a).M.toLMap (Wof a) B) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VW X1 _ (@OutAt X1 a) (mapAtOf a).M (Wof a) B σ g).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) :
    (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VW X2 _ (@OutAt X2 a) (mapAtOf a).M (Wof a) B σ (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
      (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g))).holds h := by
  obtain ⟨h1, h2, hd, rfl, hTop, hR⟩ := hC
  exact ⟨_, _, hd, rfl, hTop, vrw_transfer X1 X2 hX1 hX2 hok hW hAcc1 hR (supp_union_right hd hs)⟩

theorem frontOut_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (r : BitVec 64) :
    SupportedIn (RegionCell code ro k0 k1 a)
      (@ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE X1 (@MMi X1 a).I (@ERec2 X1 a) a.b a.pb (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r) ⊢
    @ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE X2 (@MMi X2 a).I (@ERec2 X2 a) a.b a.pb (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r := by
  rintro _ ⟨⟨q, hq⟩, hs, -⟩
  obtain ⟨h1, h2, hd, rfl, ⟨rfl, ⟨hfr, hsh, hlen, hrv, hlv, hlo, hacc, hrd⟩, hE⟩, hC⟩ := hq
  obtain ⟨h3, h4, hd2, rfl, ⟨h5, h6, hd3, rfl, ⟨h7, h8, hd4, rfl, hDecl, hV⟩, hOrd⟩, hMem⟩ := hC
  have hs2 := supp_union_right hd hs
  have hs3 := supp_union_left hs2
  have hs5 := supp_union_left hs3
  have hs7 := supp_union_left hs5
  have hs8 := supp_union_right hd4 hs5
  have hs6 := supp_union_right hd3 hs3
  have hV2 := vw_transfer X1 X2 hX1 hX2 hok (g := q.g0) hE.2 hacc.1 hV hs8
  have hA2 := acc_transfer X1 X2 hX2 hok hacc.1
  have hD2 := declAcc_transfer X2 hX2 (state_bound hok) hDecl hs7
  have hR2 := rdOK_orderCells hX2 hOrd hs6
  exact ⟨⟨q.σ0, gmap X1 X2 a q.g0, q.rs, q.d, q.ob, q.os⟩, _, _, hd, rfl,
    ⟨rfl, ⟨hfr, hsh, hlen, hrv, hlv, hlo, ⟨hA2, hD2⟩, hR2⟩, hE⟩, _, _, hd2, rfl,
    ⟨_, _, hd3, rfl, ⟨_, _, hd4, rfl, hDecl, hV2⟩, hOrd⟩, hMem⟩

/-- **The junction at `ERec2` transfers**, for every host-free `TierIn` `Ti`: `⌜ElOK a⌝`, `Ti a`,
`ExtraCells` do not read the host; the front's output by `frontOut_transfer`. -/
theorem junction_transfer (Ti : CallArgs → SepProp) (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) :
    SupportedIn (RegionCell code ro k0 k1 a) (@JRec2 X1 Ti a) ⊢ @JRec2 X2 Ti a := by
  rintro _ ⟨⟨h1, h2, hd, rfl, ⟨rfl, hok⟩, hR⟩, hs, hm⟩
  obtain ⟨h3, h4, hd2, rfl, hF, hT⟩ := hR
  have hm3 := (mapped_union_false (mapped_union_false hm).2).1
  have hs3 := supp_union_left (supp_union_right hd hs)
  have hF2 := frontOut_transfer X1 X2 hX1 hX2 hok _ _ ⟨hF, hs3, hm3⟩
  exact ⟨_, _, hd, rfl, ⟨rfl, hok⟩, _, _, hd2, rfl, hF2, hT⟩

end Items

/-! ## 4. `hT` at a supplier whose junction is `JRec2 Ti` -/

open ConLecheX86.F2.Compose.B (C R) in
theorem hT_of_parts (Ti : CallArgs → SepProp)
    (S : ∀ (k0 k1 : Nat) [XHost] [ConLecheX86.Compose.HostOf C R], ConLecheX86.Check.Code C k0 →
      ConLecheX86.Check.Code R k1 → ConLecheX86.F2.Compose.C.PartsF2 C R k0 k1)
    (hS : ∀ (k0 k1 : Nat) (X : XHost) (hH : @ConLecheX86.Compose.HostOf C R X)
      (hc : @ConLecheX86.Check.Code X.toHost C k0) (hr : @ConLecheX86.Check.Code X.toHost R k1) (a : CallArgs),
      @ConLecheX86.F2.Entries.JP X C R k0 k1 (@S k0 k1 X hH hc hr).toPartsCE a = @JRec2 X Ti a) :
    ∀ [Host] (k0 k1 : Nat) (a : CallArgs), ConLecheX86.F2.Compose.C.HostTransferS C R k0 k1
      (ConLecheX86.F2.Compose.C.JC S k0 k1) a := by
  intro _ k0 k1 a X1 X2 hX1 _ hX2 hH2
  rintro hh ⟨⟨hH, hc, hr, hJ⟩, hs, hm⟩
  have e := toHost_eq hX1 hX2
  have hJ' : (@ConLecheX86.F2.Entries.JP X1 C R k0 k1 (@ConLecheX86.F2.Compose.C.PartsF2.toPartsCE X1 C R k0 k1 (@S k0 k1 X1 hH hc hr)) a).holds hh := hJ
  rw [hS k0 k1 X1 hH hc hr a] at hJ'
  have hJ2 := junction_transfer Ti X1 X2 hX1 hX2 hh ⟨hJ', hs, hm⟩
  have hc2 : @ConLecheX86.Check.Code X2.toHost C k0 := by rw [← e]; exact hc
  have hr2 : @ConLecheX86.Check.Code X2.toHost R k1 := by rw [← e]; exact hr
  have hJ3 : (@ConLecheX86.F2.Entries.JP X2 C R k0 k1 (@ConLecheX86.F2.Compose.C.PartsF2.toPartsCE X2 C R k0 k1 (@S k0 k1 X2 hH2 hc2 hr2)) a).holds hh := by
    rw [hS k0 k1 X2 hH2 hc2 hr2 a]; exact hJ2
  exact ⟨hH2, hc2, hr2, hJ3⟩

end ConLecheX86.F2.Compose.HostT2
