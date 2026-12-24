import ConLecheX86.F2.Compose.HostT
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Store.KeptByte
import ConLecheX86.F2.Prove.F9.ArenaUnitsC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock ImageSet)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)

open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Entries.BridgeProof (union_phys_left union_phys_right_of)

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
  exact inBlock_wof a (by lia)

/-- A block of the work region at a host that writes the part `Q`, where the block lies in the part. -/
theorem wrOK_wof_offQ {Q : Nat → Prop} {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {off n : Nat} (hn : off + n ≤ Lof a) (hq : ∀ j, j < n → Q (((Wof a).toNat + (off + j)) % 2 ^ 64)) :
    @WrOK X (Wof a + BitVec.ofNat 64 off) n := by
  have e : ∀ j, ((Wof a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = ((Wof a).toNat + (off + j)) % 2 ^ 64 := fun j => by
    rw [toNat_add_ofNat, Nat.mod_add_mod, Nat.add_assoc]
  exact wrOK_of_inQ hX (fun j hj => by rw [e]; exact inBlock_wof a (by lia)) (fun j hj => by rw [e]; exact hq j hj)

theorem rdOK_wof_offQ {Q : Nat → Prop} {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {off n : Nat} (hn : off + n ≤ Lof a) :
    @RdOK X (Wof a + BitVec.ofNat 64 off) n := by
  apply rdOK_of_inQ hX
  intro j hj
  have e : ((Wof a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = ((Wof a).toNat + (off + j)) % 2 ^ 64 := by
    rw [toNat_add_ofNat, Nat.mod_add_mod, Nat.add_assoc]
  rw [e]
  exact Or.inl (inBlock_wof a (by lia))

end Off

noncomputable def freeRanges (a : CallArgs) : List (Nat × Nat) :=
  [(0, 4096), (2490368, 151552), (276828160, 524288), (277352448, 262144), (278921216, 2097152), (7113543680, 269479936), (58265728, 262144),
    (ConLecheX86.Hand.Kept.FrLx.WIN_BASE, 8 * ConLecheX86.Hand.Lx.lxWordsN), (54525952, 8 * 65536), (55050240, 8 * 131072), (58265664, 24),
    (56623104, 8 * 135168), ((mapAtOf a).M.ib, (mapAtOf a).M.cIb),
    ((mapAtOf a).M.arena + 4 * (mapAtOf a).M.arenaLimit, 4 * ((mapAtOf a).M.arenaWords - (mapAtOf a).M.arenaLimit)),
    ((mapAtOf a).M.limb, (mapAtOf a).M.cLimb), (ConLecheX86.F2.Model.Layout.W_PN, 8388608)]

/-- The part `Q` holds these blocks. -/
def FreeQ (a : CallArgs) (Q : Nat → Prop) : Prop := ∀ r ∈ freeRanges a, ∀ j, j < r.2 → Q (((Wof a).toNat + (r.1 + j)) % 2 ^ 64)

theorem hfr_sub {a : CallArgs} {Q : Nat → Prop} (h : FreeQ a Q) {r : Nat × Nat} (hr : r ∈ freeRanges a) {d n : Nat} (hn : d + n ≤ r.2) :
    ∀ j, j < n → Q (((Wof a).toNat + (r.1 + d + j)) % 2 ^ 64) := fun j hj => by
  rw [Nat.add_assoc r.1]; exact h r hr (d + j) (by lia)

theorem freeQ_true (a : CallArgs) : FreeQ a fun _ => True := fun _ _ _ _ => trivial

theorem pinArea_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    ConLecheX86.F2.Model.Layout.W_PN + 8388608 ≤ Lof a := by
  have h : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  exact Nat.le_trans (by decide) h

/-- **`WrOK o.W 8388608` transfers at `ERec2`**: with the pin area at `W' + W_PN`, every host of the
fold's shape writes it. -/
theorem pinArea_wrOK [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {X : XHost}
    {Q : Nat → Prop} (hX : FoldHostQ X Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {W : BitVec 64}
    (hW : W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) : @WrOK X W 8388608 := by
  rw [hW]
  exact wrOK_wof_offQ hX (pinArea_bound hok) (hfr (ConLecheX86.F2.Model.Layout.W_PN, 8388608) (by simp [freeRanges]))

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
  lia

/-- The arena's room above the reading's limit lies in the work region. -/
theorem room_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    (mapAtOf a).M.arena + 4 * (mapAtOf a).M.arenaLimit + 4 * ((mapAtOf a).M.arenaWords - (mapAtOf a).M.arenaLimit) ≤ Lof a := by
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]
  have hI := ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok
  have h1 := ConLecheX86.F2.Prove.F9.ClCheckCap.arena_words_endB hI
  have h2 := hI.ok.limit_le
  have h3 := hI.ok.endB_le
  lia

/-- The block's room lies in the work region. -/
theorem ib_bound {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) : (mapAtOf a).M.ib + (mapAtOf a).M.cIb ≤ Lof a := by
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hin : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).ib, (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cIb) ∈
      ConLecheX86.F2.Prove.F0.LayoutMap.areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    apply List.mem_append_left
    simp [ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas]
  exact Nat.le_trans (hM.inside _ hin) hM.endB_le

theorem limb_wrOK [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {X : XHost}
    {Q : Nat → Prop} (hX : FoldHostQ X Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    @WrOK X (ConLecheX86.Prove.View.WholeM.limbW (mapAtOf a).M.toLMap (Wof a)) (mapAtOf a).M.cLimb :=
  wrOK_wof_offQ hX (limb_bound hok) (hfr ((mapAtOf a).M.limb, (mapAtOf a).M.cLimb) (by simp [freeRanges]))

/-! ## 3. The pins' and the cap's access facts, ENV, the store and its tables -/

/-- Read-write bytes at `p + k`: the bytes `k .. k + |bs| - 1`. -/
theorem coversAt_bytes (p : BitVec 64) : ∀ (bs : List (BitVec 8)) (k : Nat),
    CoversAt ((p + BitVec.ofNat 64 k) ↦ₛ bs) p (fun j => k ≤ j ∧ j < k + bs.length)
  | [], _ => by
    intro _ _ j ⟨h1, h2⟩
    simp at h2
    lia
  | b :: bs, k => by
    have e0 : ((p + BitVec.ofNat 64 k) ↦ₛ (b :: bs)) =
        (((p + BitVec.ofNat 64 k) ↦₈ b) ∗ ((p + BitVec.ofNat 64 k + 1#64) ↦ₛ bs)) := rfl
    rw [e0, add_ofNat_assoc p k 1]
    refine coversAt_mono ?_ (coversAt_sep (coversAt_pointsTo8 (p := p) (k := k) rfl b) (coversAt_bytes p bs (k + 1)))
    intro j ⟨h1, h2⟩
    simp only [List.length_cons] at h2
    lia

theorem coversAt_bytes_base (q : BitVec 64) (bs : List (BitVec 8)) :
    CoversAt (q ↦ₛ bs) q (fun j => j < bs.length) := by
  have h := coversAt_bytes q bs 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by lia⟩) h

theorem coversAt_words32_base (q : BitVec 64) (vs : List (BitVec 32)) :
    CoversAt (q ↦₃₂* vs) q (fun j => j < 4 * vs.length) := by
  have h := coversAt_words32 q vs 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by lia⟩) h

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
    have h1 : q + BitVec.ofNat 64 j - q = BitVec.ofNat 64 j := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    exact hj'
  show (if InRegion q n (q + BitVec.ofNat 64 j) then some (HeapCell.rw (f (q + BitVec.ofNat 64 j))) else none) = _
  exact ite_eq_left e

theorem coversAt_pointsTo64_base (q v : BitVec 64) : CoversAt (q ↦₆₄ v) q (fun j => j < 8) := by
  have h := coversAt_pointsTo64 q 0 v
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by lia⟩) h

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

section Items
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {Q : Nat → Prop}

theorem pinsAccP_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S : BitVec 64}
    {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {o : ConLecheX86.Compose.OuterPins.C16.PinsG}
    (hW : o.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hP : @ConLecheX86.F2.Compose.OuterPins.C16.PinsPure X1 _ σ o) {h : Heap}
    (hM : (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X1 _ S σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat) :
    @ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP X2 _ σ o := by
  have hM2 : (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o).holds h := by
    rw [← pinsMem_eq (toHost_eqQ hX1 hX2)]; exact hM
  have hsb : o.g.sbuf.length = o.g.cap := hP.2.2.2.1.2.2.1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := tabs_length
  refine ⟨?_, pinArea_wrOK hX2 hfr hok hW, ?_, ?_, ?_⟩
  · have hc : CoversAnyAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o) o.p
        (fun j => j < (ConLecheX86.Prove.Pins.bitsOf σ.pst.buf).length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem
      exact coversAnyAt_sep_right (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _))
    have := rdOK_of_coversAnyAtQ hX2 hM2 hs hc
    rwa [bitsOf_length] at this
  · have hc : CoversAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o) o.g.sbase
        (fun j => j < o.g.sbuf.length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
      exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
        (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
          (coversAt_sep_left (coversAt_bytes_base _ _))))))))))
    have := wrOK_of_coversAtQ hX2 hM2 hs hq hc
    rwa [hsb] at this
  · have hc : CoversAnyAt (@ConLecheX86.F2.Compose.OuterPins.C16.PinsMem X2 _ S σ o)
        (@ConLecheX86.Prove.F1.PsStr.clsAddr X2) (fun j => j < ConLecheX86.Prove.F1.PsStr.clsBytes.length) := by
      unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsMem ConLecheX86.Compose.OuterPins.C16.DumpCellsR
      exact coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
        (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right (coversAnyAt_sep_right
          (coversAnyAt_sep_right (coversAnyAt_sep_right
            (coversAnyAt_sep_left (coversAnyAt_bytesRO_base _ _)))))))))))
    have := rdOK_of_coversAnyAtQ hX2 hM2 hs hc
    rwa [clsBytes_length] at this
  · have base : ∀ {q : BitVec 64} {n : Nat}, CoversAnyAt (@ConLecheX86.Prove.PinsC16.PinTabs X2) q (fun j => j < n) →
        @RdOK X2 q n := by
      intro q n hc
      refine rdOK_of_coversAnyAtQ hX2 hM2 hs ?_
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

theorem envAcc_transfer (X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) {S : BitVec 64}
    {e : ConLecheX86.Prove.Env.EnvImg} {h : Heap} (hC : (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S e).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat) :
    @ConLecheX86.Prove.Env.EnvAcc X2 e := by
  unfold ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR at hC
  refine ⟨wrOK_of_coversAtQ hX2 hC hs hq ?_, wrOK_of_coversAtQ hX2 hC hs hq ?_, wrOK_of_coversAtQ hX2 hC hs hq ?_,
    wrOK_of_coversAtQ hX2 hC hs hq ?_⟩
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

theorem storeTAcc_transfer (X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) {S : BitVec 64}
    {i : ConLecheX86.Prove.Store.StoreTImg} {h : Heap}
    (hC : (ConLecheX86.Prove.Store.BvarCells S i.bv ∗ ConLecheX86.Prove.Store.GenCells S i.gen).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat)
    (lb : i.bv.slots.length = 65536) (lg : i.gen.slots.length = i.gen.n) :
    (@ConLecheX86.Prove.Store.storeT2 X2).acc S i := by
  show @ConLecheX86.Prove.Store.BvarAcc X2 i.bv ∧ @ConLecheX86.Prove.Store.GenAcc X2 i.gen
  unfold ConLecheX86.Prove.Store.BvarCells ConLecheX86.Prove.Store.GenCells at hC
  refine ⟨?_, ?_⟩
  · show @WrOK X2 i.bv.base (4 * 65536)
    rw [← lb]
    exact wrOK_of_coversAtQ hX2 hC hs hq (coversAt_sep_left (coversAt_sep_right (coversAt_store_words32_base _ _)))
  · show @WrOK X2 i.gen.base (8 * i.gen.n)
    rw [← lg]
    exact wrOK_of_coversAtQ hX2 hC hs hq (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_words64_base _ _))))))))

omit [Host] in
theorem coversAt_x2Held (S b : BitVec 64) (off : Bool) (m : ConLecheX86.Model.FormSets.Sets) :
    CoversAt (ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs S b off m) b (fun j => j < ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES) := by
  intro h hh
  obtain ⟨i, hi⟩ := hh
  change (⌜ConLecheX86.F2.Prove.Kept.SecondX.X2Is off i m ∧ i.base = b⌝ ∗ ConLecheX86.F2.Prove.Kept.SecondX.X2Cells S i).holds h at hi
  rw [pure_sepConj] at hi
  obtain ⟨⟨hr, rfl⟩, hc⟩ := hi
  obtain ⟨m', hr, -⟩ := hr.core
  have l1 : 8 * i.ws.length = ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES := by rw [hr.len]; decide
  revert h
  show CoversAt (ConLecheX86.F2.Prove.Kept.SecondX.X2Cells S i) i.base _
  unfold ConLecheX86.F2.Prove.Kept.SecondX.X2Cells
  refine coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_mono ?_ (coversAt_words64_base i.base i.ws))))
  intro j hj
  show j < 8 * i.ws.length
  rw [l1]; exact hj

theorem keptAccW_transfer (X1 X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    {h : Heap}
    (hC : (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (mapAtOf a).M (Wof a) B k).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat)
    (hA1 : @ConLecheX86.F2.Prove.View.WholeM.keptAccW X1 (mapAtOf a).M (Wof a) B k)
    (hlbv : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (h1m : k.t1m.slots.length = k.t1m.n) (h1n : k.t1m.bits.length = ConLecheX86.Prove.Store.bitWords)
    (h2m : k.t2m.slots.length = k.t2m.n) (hsp : k.rule.spare.length = 65536) :
    @ConLecheX86.F2.Prove.View.WholeM.keptAccW X2 (mapAtOf a).M (Wof a) B k := by
  obtain ⟨-, -, -, -, -, -, hw, -, hS, -, -, ⟨-, h1b, -⟩, -, hM1⟩ := hA1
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
    ConLecheX86.Hand.Kept.FrXs.cells ConLecheX86.Hand.Kept.FrXs.tabCells ConLecheX86.Hand.Kept.FrXs.cntCells
    ConLecheX86.Hand.Kept.FrXs.maskCells ConLecheX86.Hand.Kept.HmW.cells ConLecheX86.Hand.Kept.FrXs.stkCells ConLecheX86.Hand.Kept.FrCtx.cells
    ConLecheX86.Hand.Kept.FrCtx.tabCells ConLecheX86.Hand.Kept.FrAsk.cells ConLecheX86.Hand.Kept.FrAsk.rkCells ConLecheX86.Hand.Kept.FrAsk.hotCells
    ConLecheX86.Hand.Kept.FrHome.cells ConLecheX86.F2.Prove.Kept.PairHome.HCells ConLecheX86.Hand.Kept.FrLater.cells at hC
  refine ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      wrOK_of_coversAtQ hX2 hC hs hq (coversAt_sep_left (by
        repeat with_reducible refine coversAt_sep_right ?_
        exact coversAt_x2Held _ _ _ _))⟩,
    wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      by rw [show (524288 : Nat) = 8 * k.rule.spare.length by rw [hsp]]; exact wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)⟩,
    wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hw,
    limb_wrOK hX2 hfr hok, hS, wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), ⟨rdOK_of_coversAtQ hX2 hC hs ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · covers_rw
  · rw [show ConLecheX86.Prove.F5.Read.lbvWords = k.lbvI.ws.length from hlbv.symm]
    exact rdOK_of_coversAtQ hX2 hC hs (by covers_rw)
  · rw [show ConLecheX86.Prove.F5.Read.lbvWords = k.lbvI.ws.length from hlbv.symm]
    exact wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)
  · refine ⟨?_, h1b, ?_⟩
    · show @WrOK X2 k.t1m.base (8 * k.t1m.n)
      rw [← h1m]
      exact wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)
    · rw [← h1n]
      exact wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)
  · show @WrOK X2 k.t2m.base (8 * k.t2m.n)
    rw [← h2m]
    exact wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)
  · have hL : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
    show (@WrOK X2 k.mem.base (8 * k.mem.ws.length) ∧ @WrOK X2 k.mem.base2 (8 * k.mem.ws2.length) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.LongAcc X2 (Wof a) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.TagAcc X2 (Wof a) k.mem) ∧
      @ConLecheX86.F2.Prove.Kept.MemoTable.FrAcc X2 (Wof a) k.mem.fr
    refine ⟨⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      ⟨wrOK_wof_offQ hX2 (off := 2490368) (n := 147456) (Nat.le_trans (by decide) hL) (hfr_sub hfr (r := (2490368, 151552)) (by simp [freeRanges]) (d := 0) (by decide)), hM1.1.2.2.1.2⟩,
      ⟨wrOK_wof_offQ hX2 (off := 276828160) (n := 524288) (Nat.le_trans (by decide) hL) (hfr (276828160, 524288) (by simp [freeRanges])),
        wrOK_wof_offQ hX2 (off := 277352448) (n := 262144) (Nat.le_trans (by decide) hL) (hfr (277352448, 262144) (by simp [freeRanges])), hM1.1.2.2.2.2.2.1,
        wrOK_wof_offQ hX2 (off := 278921216) (n := 2097152) (Nat.le_trans (by decide) hL) (hfr (278921216, 2097152) (by simp [freeRanges])), hM1.1.2.2.2.2.2.2.2.1,
        @ConLecheX86.Hand.Kept.TblHead.wkAcc_nums X2 _
          (wrOK_wof_offQ hX2 (off := 58265728) (n := 262144) (Nat.le_trans (by decide) hL) (hfr (58265728, 262144) (by simp [freeRanges])))
          (wrOK_wof_offQ hX2 (off := 7248805888) (n := 134217728) (Nat.le_trans (by decide) hL) (hfr_sub hfr (r := (7113543680, 269479936)) (by simp [freeRanges]) (d := 135262208) (by decide)))
          (wrOK_wof_offQ hX2 (off := 7114061824) (n := 134742016) (Nat.le_trans (by decide) hL) (hfr_sub hfr (r := (7113543680, 269479936)) (by simp [freeRanges]) (d := 518144) (by decide)))⟩⟩, ?_⟩
    show @ConLecheX86.Hand.Kept.FrLpu.Acc X2 (Wof a) k.mem.fr.lpu ∧ ConLecheX86.Hand.Kept.FrLx.Acc (Wof a) k.mem.fr.lx ∧
      @ConLecheX86.Hand.Kept.FrWsc.Acc X2 (Wof a) k.mem.fr.wsc ∧ @ConLecheX86.Hand.Kept.FrLlq.Acc X2 (Wof a) k.mem.fr.llq ∧
      @ConLecheX86.Hand.Kept.FrPwm.Acc X2 (Wof a) k.mem.fr.pwm ∧ @ConLecheX86.Hand.Kept.FrXs.Acc X2 (Wof a) k.mem.fr.xs ∧
      @ConLecheX86.Hand.Kept.FrCtx.Acc X2 (Wof a) k.mem.fr.ctx ∧ @ConLecheX86.Hand.Kept.FrAsk.Acc X2 (Wof a) k.mem.fr.ask ∧
      @ConLecheX86.Hand.Kept.FrHome.Acc X2 (Wof a) k.mem.fr.home ∧ @ConLecheX86.Hand.Kept.FrLater.Acc X2 (Wof a) k.mem.fr.later
    exact ⟨⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.1.2.2.2.1, hM1.2.1.2.2.2.2.1,
      wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.1.2.2.2.2.2.2.2.2⟩,
      ⟨⟨wrOK_wof_offQ hX2 (off := ConLecheX86.Hand.Kept.FrLx.WIN_BASE) (n := 8 * ConLecheX86.Hand.Lx.lxWordsN)
          (Nat.le_trans (by decide) hL) (hfr (ConLecheX86.Hand.Kept.FrLx.WIN_BASE, 8 * ConLecheX86.Hand.Lx.lxWordsN) (by simp [freeRanges])),
        rdOK_wof_offQ hX2 (off := 3632) (n := 8) (Nat.le_trans (by decide) hL), rfl⟩, hM1.2.2.1.2⟩,
      ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.1.2⟩,
      ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.2.1.2⟩,
      ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.2.2.1.2⟩,
      ⟨⟨hM1.2.2.2.2.2.2.1.1.1, wrOK_of_coversAtQ hX2 hC hs hq (by
          repeat (first
            | with_reducible exact coversAt_sep_left (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
                (coversAt_memRegion_base _ _ (by have := k.mem.fr.xs.lim.isLt; lia)))))
            | with_reducible refine coversAt_sep_right ?_)), hM1.2.2.2.2.2.2.1.1.2.2⟩,
        wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)⟩,
      ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.2.2.2.2.1.2.1,
        ⟨wrOK_wof_offQ hX2 (off := 54525952) (n := 8 * 65536) (Nat.le_trans (by decide) hL) (hfr (54525952, 8 * 65536) (by simp [freeRanges])),
        wrOK_wof_offQ hX2 (off := 55050240) (n := 8 * 131072) (Nat.le_trans (by decide) hL) (hfr (55050240, 8 * 131072) (by simp [freeRanges]))⟩,
        wrOK_wof_offQ hX2 (off := 2637824) (n := 4096) (Nat.le_trans (by decide) hL) (hfr_sub hfr (r := (2490368, 151552)) (by simp [freeRanges]) (d := 147456) (by decide))⟩,
      ⟨wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.2.2.2.2.2.1.2.1, wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw)⟩,
      wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw),
      ⟨wrOK_wof_offQ hX2 (off := 58265664) (n := 24) (Nat.le_trans (by decide) hL) (hfr (58265664, 24) (by simp [freeRanges])), wrOK_of_coversAtQ hX2 hC hs hq (by covers_rw), hM1.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- The byte `x` lies in the block of `n` bytes at `p`. -/
def InList (p : BitVec 64) (n : Nat) (x : BitVec 64) : Prop := ∃ j, j < n ∧ x = p + BitVec.ofNat 64 j

omit [Host] in
/-- A writable cell of the one side is no cell of the other. -/
theorem not_both_left {h1 h2 : Heap} (hd : h1.Disjoint h2) {x : BitVec 64} {b : BitVec 8} {c : HeapCell} (h : h1.phys x = some (.rw b)) (hx : h2.phys x = some c) : False := by
  rcases hd.1 x with h0 | h0 | ⟨r, h3, -⟩
  · rw [h] at h0; cases h0
  · rw [hx] at h0; cases h0
  · rw [h] at h3; cases h3

omit [Host] in
theorem not_both_right {h1 h2 : Heap} (hd : h1.Disjoint h2) {x : BitVec 64} {b : BitVec 8} {c : HeapCell} (hx : h1.phys x = some c) (h : h2.phys x = some (.rw b)) : False := by
  rcases hd.1 x with h0 | h0 | ⟨r, -, h3⟩
  · rw [hx] at h0; cases h0
  · rw [h] at h0; cases h0
  · rw [h] at h3; cases h3

omit [Host] in
/-- **Two sides of a separation**: a byte of a block that the one side holds is no cell of the other side. -/
theorem not_inList {P : SepProp} {h1 h2 : Heap} (hd : h1.Disjoint h2) (hP : P.holds h1) {p : BitVec 64} {n : Nat} (hc : CoversAt P p fun j => j < n) {x : BitVec 64} {c : HeapCell}
    (hx : h2.phys x = some c) : ¬ InList p n x := by
  rintro ⟨j, hj, rfl⟩
  obtain ⟨b, hb⟩ := hc h1 hP j hj
  exact not_both_left hd hb hx

omit [Host] in
theorem not_inList_right {P : SepProp} {h1 h2 : Heap} (hd : h1.Disjoint h2) (hP : P.holds h2) {p : BitVec 64} {n : Nat} (hc : CoversAt P p fun j => j < n) {x : BitVec 64} {c : HeapCell}
    (hx : h1.phys x = some c) : ¬ InList p n x := by
  rintro ⟨j, hj, rfl⟩
  obtain ⟨b, hb⟩ := hc h2 hP j hj
  exact not_both_right hd hx hb

omit [Host] in
/-- A block inside a block that an assertion holds. -/
theorem coversAt_within {P : SepProp} {p : BitVec 64} {N o n : Nat} (h : CoversAt P p fun j => j < N) (hn : o + n ≤ N) : CoversAt P (p + BitVec.ofNat 64 o) fun j => j < n := fun hh hP j hj => by
  have := h hh hP (o + j) (by lia)
  rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at this

theorem storeAcc_part (X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (h4096 : 4096 ≤ Lof a)
    {B : BitVec 64} {img : ConLecheX86.Prove.Store.StoreImg2} {h : Heap} (hC : (ConLecheX86.Prove.Store.StoreCells2 B (Wof a) img).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat ∨ InList B (4 * img.us.length) x)
    (l1 : img.tapp.slots.length = img.tapp.n) (l2 : img.tlam.slots.length = img.tlam.n) (l3 : img.tpi.slots.length = img.tpi.n)
    {fl : Nat} {old : ConLecheX86.Model.Store} (hin : ∀ (g : Nat) (v : ConLecheX86.Model.Node), old.node? g = some v → g + v.units ≤ img.us.length)
    (hQf : ∀ j, 4 * fl ≤ j → j < 4 * img.us.length → Q (B + BitVec.ofNat 64 j).toNat) (hQk : ∀ x, ConLecheX86.Prove.Store.KeptByte B old x → Q x.toNat) :
    @ConLecheX86.Prove.Store.StoreAcc2 X2 B (Wof a) { img with fl := fl, old := old } := by
  have hA : CoversAt (ConLecheX86.Prove.Store.StoreCells2 B (Wof a) img) B (fun j => j < 4 * img.us.length) := by
    unfold ConLecheX86.Prove.Store.StoreCells2
    exact coversAt_sep_left (coversAt_words32_base _ _)
  have arena : ∀ {o n : Nat}, o + n ≤ 4 * img.us.length → (∀ j, j < n → Q (B + BitVec.ofNat 64 (o + j)).toNat) → @WrOK X2 (B + BitVec.ofNat 64 o) n := fun {o n} ho hQ => by
    apply wrOK_of_inQ hX2
    · intro j hj
      obtain ⟨b, hb⟩ := coversAt_within hA ho h hC j hj
      have h' : ConLecheX86.Check.V2.InBlock a.work a.wlen (B + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat := hs _ _ hb
      rwa [toNat_add_ofNat] at h'
    · intro j hj
      have h' := hQ j hj
      rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, toNat_add_ofNat] at h'
  have hrd : @RdOK X2 B (4 * img.us.length) := rdOK_of_coversAtQ hX2 hC hs hA
  have hC' := hC
  unfold ConLecheX86.Prove.Store.StoreCells2 at hC'
  obtain ⟨h1, h2, hd, rfl, hU, hT⟩ := hC'
  have hs2 := supp_union_right hd hs
  have hq2 : ∀ x c, h2.phys x = some c → Q x.toNat := fun x c hx => (hq x c (union_phys_right_of hd hx)).resolve_right (not_inList hd hU (coversAt_words32_base _ _) hx)
  unfold ConLecheX86.Prove.Store.HotCellsApp2 ConLecheX86.Prove.Store.HotCellsLam2 ConLecheX86.Prove.Store.HotCellsPi2 at hT
  refine ⟨?_, hrd, ?_, ?_, ?_, ?_, ?_⟩
  · have := wrOK_wof_offQ hX2 (off := 0) (n := 4096) (by lia) (hfr (0, 4096) (by simp [freeRanges]))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · show @WrOK X2 img.tapp.base (4 * img.tapp.n)
    rw [← l1]
    exact wrOK_of_coversAtQ hX2 hT hs2 hq2 (by covers_rw)
  · show @WrOK X2 img.tlam.base (4 * img.tlam.n)
    rw [← l2]
    exact wrOK_of_coversAtQ hX2 hT hs2 hq2 (by covers_rw)
  · show @WrOK X2 img.tpi.base (4 * img.tpi.n)
    rw [← l3]
    exact wrOK_of_coversAtQ hX2 hT hs2 hq2 (by covers_rw)
  · show @WrOK X2 (B + BitVec.ofNat 64 (4 * fl)) (4 * (img.us.length - fl))
    by_cases hl : fl ≤ img.us.length
    · exact arena (by lia) fun j hj => hQf _ (Nat.le_add_right _ _) (by lia)
    · intro j hj; exact absurd hj (by lia)
  · intro g v hv
    have hgu := hin g v hv
    exact @ConLecheX86.Prove.Store.nodeWr_of X2 _ _ _ fun r hr => by
      have hu := @ConLecheX86.Prove.Store.keptOf_units X2 v r hr
      exact arena (by lia) fun j hj => hQk _ ⟨g, v, hv, r, hr, j, hj, rfl⟩

def reImg (w : ConLecheX86.F2.Prove.View.WholeImg) (fl : Nat) (old : ConLecheX86.Model.Store) : ConLecheX86.F2.Prove.View.WholeImg := { w with img := { w.img with fl := fl, old := old } }

/-- It stands for the same state. -/
theorem wholeRep_retie {X : XHost} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : ConLecheX86.Model.Lim2} {fe : ConLecheX86.Model.EnvV} {w : ConLecheX86.F2.Prove.View.WholeImg} {σ : ConLecheX86.Model.RState}
    {fl : Nat} {old : ConLecheX86.Model.Store} (h : @ConLecheX86.F2.Prove.View.WholeM.WholeRep X M L2 fe w σ) (hr : ConLecheX86.Prove.Store.Retie σ.store w.img fl old) :
    @ConLecheX86.F2.Prove.View.WholeM.WholeRep X M L2 fe (reImg w fl old) σ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.retie hr, h2, ?_, h4, ?_⟩
  · obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h3
    exact ⟨by cases h8; constructor <;> assumption, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · obtain ⟨h6, h7⟩ := h5
    exact ⟨by cases h6; constructor <;> assumption, h7⟩

/-- **Beside the arena and the names' handles**: where every cell of the view's first groups lies in the part, in the arena or among the names' handles, the cells of the tables, of the environment and of all that
stands behind the handles lie in the part. -/
theorem beside_view {B S : BitVec 64} {img : ConLecheX86.Prove.Store.StoreImg2} {hs : List (BitVec 32)} {h1 h3 h5 h7 h8 : Heap} (hd1 : h1.Disjoint (h3.union (h5.union (h7.union h8))))
    (hd2 : h3.Disjoint (h5.union (h7.union h8))) (hd3 : h5.Disjoint (h7.union h8)) (hd4 : h7.Disjoint h8) (hC : (ConLecheX86.Prove.Store.StoreCells2 B S img).holds h1)
    (hH : (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs).holds h7)
    (hq : ∀ x c, (h1.union (h3.union (h5.union (h7.union h8)))).phys x = some c → Q x.toNat ∨ InList B (4 * img.us.length) x ∨ InList (S + 8192#64) (4 * hs.length) x) :
    (∀ x c, h1.phys x = some c → Q x.toNat ∨ InList B (4 * img.us.length) x) ∧ (∀ x c, h3.phys x = some c → Q x.toNat) ∧ (∀ x c, h5.phys x = some c → Q x.toNat) ∧
      ∀ x c, h8.phys x = some c → Q x.toNat := by
  have hA : CoversAt (ConLecheX86.Prove.Store.StoreCells2 B S img) B (fun j => j < 4 * img.us.length) := by
    unfold ConLecheX86.Prove.Store.StoreCells2
    exact coversAt_sep_left (coversAt_words32_base _ _)
  have h7c : ∀ x, InList (S + 8192#64) (4 * hs.length) x → ∃ b, h7.phys x = some (.rw b) := fun x ⟨j, hj, e⟩ => e ▸ coversAt_store_words32_base _ _ h7 hH j hj
  have h6c : ∀ x, InList (S + 8192#64) (4 * hs.length) x → ∃ b, (h7.union h8).phys x = some (.rw b) := fun x hx => (h7c x hx).imp fun _ => union_phys_left
  have h4c : ∀ x, InList (S + 8192#64) (4 * hs.length) x → ∃ b, (h5.union (h7.union h8)).phys x = some (.rw b) := fun x hx => (h6c x hx).imp fun _ => union_phys_right_of hd3
  have h2q : ∀ x c, (h3.union (h5.union (h7.union h8))).phys x = some c → Q x.toNat ∨ InList (S + 8192#64) (4 * hs.length) x := fun x c hx => by
    rcases hq x c (union_phys_right_of hd1 hx) with h | h | h
    · exact Or.inl h
    · exact absurd h (not_inList hd1 hC hA hx)
    · exact Or.inr h
  have h2c : ∀ x, InList (S + 8192#64) (4 * hs.length) x → ∃ b, (h3.union (h5.union (h7.union h8))).phys x = some (.rw b) := fun x hx => (h4c x hx).imp fun _ => union_phys_right_of hd2
  have h1q : ∀ x c, h1.phys x = some c → Q x.toNat ∨ InList B (4 * img.us.length) x := fun x c hx => by
    rcases hq x c (union_phys_left hx) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨b, hb⟩ := h2c x h; exact (not_both_right hd1 hx hb).elim
  refine ⟨h1q, fun x c hx => (h2q x c (union_phys_left hx)).resolve_right fun h => ?_, fun x c hx => (h2q x c (union_phys_right_of hd2 (union_phys_left hx))).resolve_right fun h => ?_,
    fun x c hx => (h2q x c (union_phys_right_of hd2 (union_phys_right_of hd3 (union_phys_right_of hd4 hx)))).resolve_right fun h => ?_⟩
  · obtain ⟨b, hb⟩ := h4c x h; exact not_both_right hd2 hx hb
  · obtain ⟨b, hb⟩ := h6c x h; exact not_both_right hd3 hx hb
  · obtain ⟨b, hb⟩ := h7c x h; exact not_both_left hd4 hb hx

theorem wholeAcc_transfer (X1 X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64} {w : ConLecheX86.F2.Prove.View.WholeImg}
    {fe : ConLecheX86.Model.EnvV} {σ : ConLecheX86.Model.RState} {R : SepProp} {h : Heap}
    (hC : (ConLecheX86.Prove.Store.StoreCells2 B (Wof a) w.img ∗
      (@ConLecheX86.Prove.Store.storeT2 X1).cells (Wof a) w.tv ∗
      ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a) w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (Wof a + 8192#64) w.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW (mapAtOf a).M (Wof a) B w.kept ∗ R).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat ∨ InList B (4 * w.img.us.length) x ∨ InList (Wof a + 8192#64) (4 * w.hs.length) x)
    {fl : Nat} {old : ConLecheX86.Model.Store} (hr : ConLecheX86.Prove.Store.Retie σ.store w.img fl old)
    (hQf : ∀ j, 4 * fl ≤ j → j < 4 * w.img.us.length → Q (B + BitVec.ofNat 64 j).toNat) (hQk : ∀ x, ConLecheX86.Prove.Store.KeptByte B old x → Q x.toNat)
    (hR : @ConLecheX86.F2.Prove.View.WholeM.WholeRep X1 (mapAtOf a).M (L2At a) fe w σ)
    (hA1 : @ConLecheX86.F2.Prove.View.WholeM.WholeAcc X1 (mapAtOf a).M (Wof a) B w) :
    @ConLecheX86.F2.Prove.View.WholeM.WholeAcc X2 (mapAtOf a).M (Wof a) B (reImg w fl old) := by
  obtain ⟨h1, h2, hd1, rfl, hSt, hC2⟩ := hC
  have hs1 := supp_union_left hs
  have hs2 := supp_union_right hd1 hs
  obtain ⟨h3, h4, hd2, rfl, hTb, hC3⟩ := hC2
  have hs3 := supp_union_left hs2
  have hs4 := supp_union_right hd2 hs2
  obtain ⟨h5, h6, hd3, rfl, hEnv, hC4⟩ := hC3
  have hs5 := supp_union_left hs4
  have hs6 := supp_union_right hd3 hs4
  obtain ⟨h7, h8, hd4, rfl, hHs, hC5⟩ := hC4
  have hs8 := supp_union_right hd4 hs6
  obtain ⟨h9, h10, -, rfl, hK, -⟩ := hC5
  have hs9 := supp_union_left hs8
  obtain ⟨hq1, hq3, hq5, hq8⟩ := beside_view hd1 hd2 hd3 hd4 hSt hHs hq
  have hq9 := supp_union_left (Q := fun x _ => Q x.toNat) hq8
  obtain ⟨rImg, rT, -, -, rK⟩ := hR
  exact ⟨storeAcc_part X2 hX2 hfr (state_bound hok) hSt hs1 hq1 rImg.tapp.len rImg.tlam.len rImg.tpi.len hr.inside hQf hQk,
    storeTAcc_transfer X2 hX2 hTb hs3 hq3 rT.1.len rT.2.1.len, envAcc_transfer X2 hX2 hEnv hs5 hq5,
    keptAccW_transfer X1 X2 hX2 hfr hok hK hs9 hq9 hA1.2.2.2 rK.1.lbvLen rK.1.krel.t12.side1.ok.len
      rK.1.krel.t12.t1ok.bitLen rK.1.krel.t12.side2.ok.len rK.1.side.spare.1⟩

theorem pinsCells_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S B : BitVec 64}
    {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {o : ConLecheX86.Compose.OuterPins.C16.PinsG}
    (hW : o.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) {h : Heap}
    (hC : (@ConLecheX86.F2.Compose.OuterPins.C16.cells X1 _ S B σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat) :
    (@ConLecheX86.F2.Compose.OuterPins.C16.cells X2 _ S B σ o).holds h := by
  obtain ⟨h5, h6, hd3, rfl, ⟨rfl, hPP⟩, hPM⟩ := hC
  have hs6 := supp_union_right hd3 hs
  have hAcc := pinsAccP_transfer X1 X2 hX1 hX2 hfr hok hW hPP hPM hs6 (supp_union_right (Q := fun x _ => Q x.toNat) hd3 hq)
  have hPM2 := hPM
  rw [pinsMem_eq (toHost_eqQ hX1 hX2)] at hPM2
  exact ⟨_, _, hd3, rfl,
    ⟨rfl, hPP.1, hPP.2.1, hPP.2.2.1, hPP.2.2.2.1, hPP.2.2.2.2.1, hPP.2.2.2.2.2.1, hPP.2.2.2.2.2.2.1, hAcc⟩, hPM2⟩

theorem capCells_transfer (X1 X2 : XHost)
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} {S B : BitVec 64} {L2 : ConLecheX86.Model.Lim2} {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2}
    {g : ConLecheX86.Compose.OuterCap.CapG} {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X1 _ (@ConLecheX86.F2.Compose.OuterCap.capOuterM X1 _ M L) S B σ g).holds h) :
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X2 _ (@ConLecheX86.F2.Compose.OuterCap.capOuterM X2 _ M L) S B σ g).holds h := by
  obtain ⟨h7, h8, hd4, rfl, ⟨rfl, hCP⟩, hCC⟩ := hC
  exact ⟨_, _, hd4, rfl, ⟨rfl, hCP.1, hCP.2⟩, hCC⟩

theorem outCells_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {S B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {o : @ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.O X1 _ (@OutAt X1 a)}
    (hW : o.1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X1 _ (@OutAt X1 a) S B σ o).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat) :
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.Outer.cells X2 _ (@OutAt X2 a) S B σ o).holds h := by
  obtain ⟨h1, h2, hd, rfl, hA, hCap⟩ := hC
  obtain ⟨h3, h4, hd2, rfl, hPins, hRest⟩ := hA
  have hP2 := pinsCells_transfer (B := B) X1 X2 hX1 hX2 hfr hok hW hPins (supp_union_left (supp_union_left hs)) (supp_union_left (Q := fun x _ => Q x.toNat) (supp_union_left (Q := fun x _ => Q x.toNat) hq))
  have hC2 := capCells_transfer X1 X2 hCap
  exact ⟨_, _, hd, rfl, ⟨_, _, hd2, rfl, hP2, hRest⟩, hC2⟩

/-- **Items 8-17 together: the view without the ENV_TOP word, `VRW`, transfers**, on the same heap, from
the ghost `g` to `gmap g`, at `ElOK a`, with the pin area at `W' + W_PN` and `AccW` at `X1` (which `AccD` gives in
the junction). The cells are the same; the outer part by `outCells_transfer`; `PureW`'s `WholeRep` is the same,
and its `AccW → WholeAcc` holds at `X2` by `wholeAcc_transfer`. -/
theorem vrw_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {g : @ConLecheX86.F2.Prove.F9.IfaceWhole.DG X1 _ (@OutAt X1 a)}
    (hW : (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g).1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hAcc1 : @ConLecheX86.Prove.F9.IfaceWholeM.AccW X1 (mapAtOf a).M.toLMap (Wof a) B) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW X1 _ (@OutAt X1 a) (mapAtOf a).M (Wof a) B σ g).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat ∨ InList B (4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img.us.length) x ∨ InList (Wof a + 8192#64) (4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).hs.length) x)
    {fl : Nat} {old : ConLecheX86.Model.Store} (hr : ConLecheX86.Prove.Store.Retie σ.rs.store (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img fl old)
    (hQf : ∀ j, 4 * fl ≤ j → j < 4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img.us.length → Q (B + BitVec.ofNat 64 j).toNat) (hQk : ∀ x, ConLecheX86.Prove.Store.KeptByte B old x → Q x.toNat) :
    (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW X2 _ (@OutAt X2 a) (mapAtOf a).M (Wof a) B σ (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a) (reImg (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g) fl old) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
      (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g))).holds h := by
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW at hC ⊢
  have hC' := hC
  obtain ⟨h1, h2, hd1, rfl, hSt, h3, h4, hd2, rfl, hTb, h5, h6, hd3, rfl, hEnv, h7, h8, hd4, rfl, hHs,
    h9, h10, hd5, rfl, hK, h11, h12, hd6, rfl, hKn, h13, h14, hd7, rfl, hO, rfl, hPure⟩ := hC
  have hs13 := supp_union_left (supp_union_right hd6 (supp_union_right hd5
    (supp_union_right hd4 (supp_union_right hd3 (supp_union_right hd2 (supp_union_right hd1 hs))))))
  have hq13 := supp_union_left (Q := fun x _ => Q x.toNat) (supp_union_right (Q := fun x _ => Q x.toNat) hd6 (supp_union_right (Q := fun x _ => Q x.toNat) hd5
    (beside_view hd1 hd2 hd3 hd4 hSt hHs hq).2.2.2))
  have hO2 := outCells_transfer (B := B) (σ := σ) (o := @ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g)
    X1 X2 hX1 hX2 hfr hok hW hO hs13 hq13
  have hWA2 := wholeAcc_transfer X1 X2 hX2 hfr hok hC' hs hq hr hQf hQk hPure.1 (hPure.2.1 hAcc1)
  refine ⟨_, _, hd1, rfl, hSt, _, _, hd2, rfl, hTb, _, _, hd3, rfl, hEnv, _, _, hd4, rfl, hHs,
    _, _, hd5, rfl, hK, _, _, hd6, rfl, hKn, _, _, hd7, rfl, hO2, rfl, ?_⟩
  exact ⟨wholeRep_retie hPure.1 hr, fun _ => hWA2, hPure.2.2.1, hPure.2.2.2.1, hPure.2.2.2.2.1.of_tabs rfl rfl rfl, hPure.2.2.2.2.2⟩

/-- **The view `VW` transfers**: the ENV_TOP word reads only the ghost's image, then `vrw_transfer`. -/
theorem vw_transfer (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (L2At a)} {g : @ConLecheX86.F2.Prove.F9.IfaceWhole.DG X1 _ (@OutAt X1 a)}
    (hW : (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g).1.1.W = Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN)
    (hAcc1 : @ConLecheX86.Prove.F9.IfaceWholeM.AccW X1 (mapAtOf a).M.toLMap (Wof a) B) {h : Heap}
    (hC : (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VW X1 _ (@OutAt X1 a) (mapAtOf a).M (Wof a) B σ g).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hq : ∀ x c, h.phys x = some c → Q x.toNat ∨ InList B (4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img.us.length) x ∨ InList (Wof a + 8192#64) (4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).hs.length) x)
    {fl : Nat} {old : ConLecheX86.Model.Store} (hr : ConLecheX86.Prove.Store.Retie σ.rs.store (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img fl old)
    (hQf : ∀ j, 4 * fl ≤ j → j < 4 * (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g).img.us.length → Q (B + BitVec.ofNat 64 j).toNat) (hQk : ∀ x, ConLecheX86.Prove.Store.KeptByte B old x → Q x.toNat) :
    (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VW X2 _ (@OutAt X2 a) (mapAtOf a).M (Wof a) B σ (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a) (reImg (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g) fl old) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
      (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g) (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g))).holds h := by
  obtain ⟨h1, h2, hd, rfl, hTop, hR⟩ := hC
  exact ⟨_, _, hd, rfl, hTop, vrw_transfer X1 X2 hX1 hX2 hfr hok hW hAcc1 hR (supp_union_right hd hs) (fun x c hc => hq x c (union_phys_right_of hd hc)) hr hQf hQk⟩

end Items

/-! ## 4. `hT` at a supplier whose junction is `JRec2 Ti` -/

end ConLecheX86.F2.Compose.HostT2
