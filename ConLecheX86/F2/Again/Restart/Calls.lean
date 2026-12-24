import ConLecheX86.F2.Again.Restart.ZeroAgain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Cap16.ZeroSide (zwC)

namespace ConLecheX86.F2.Again.Restart

/-- The areas of the group `zA`, in the text's order. -/
abbrev aA : List (Nat × Nat) := [(2490368, 147456), (2785280, 65536), (2850816, 262144), (3145728, 262144), (4194304, 16777216), (20971520, 16777216), (37748736, 16777216), (54525952, 1572864)]

/-- The same, the last one first: as they stand in the list of what is done. -/
abbrev dA : List (Nat × Nat) := [(54525952, 1572864), (37748736, 16777216), (20971520, 16777216), (4194304, 16777216), (3145728, 262144), (2850816, 262144), (2785280, 65536), (2490368, 147456)]

/-- The areas of the group `zB`, in the text's order. -/
abbrev aB : List (Nat × Nat) := [(56623104, 1081344), (56098816, 524288), (6979325952, 134217728), (67108864, 201326592), (268435456, 8388608), (276824064, 58720256), (520093696, 16777216), (536870912, 16777216), (553648128, 16777216)]

/-- The same, the last one first: as they stand in the list of what is done. -/
abbrev dB : List (Nat × Nat) := [(553648128, 16777216), (536870912, 16777216), (520093696, 16777216), (276824064, 58720256), (268435456, 8388608), (67108864, 201326592), (6979325952, 134217728), (56098816, 524288), (56623104, 1081344)]

/-- The areas of the group `zD`, in the text's order. -/
abbrev aD : List (Nat × Nat) := [(587202560, 16777216), (922746880, 134217728), (1056964608, 16777216), (2751463424, 134217728), (2885681152, 268435456), (3154116608, 67108864), (7516192768, 33554432)]

/-- The same, the last one first: as they stand in the list of what is done. -/
abbrev dD : List (Nat × Nat) := [(7516192768, 33554432), (3154116608, 67108864), (2885681152, 268435456), (2751463424, 134217728), (1056964608, 16777216), (922746880, 134217728), (587202560, 16777216)]

/-- The areas of the group `zE`, in the text's order. -/
abbrev aE : List (Nat × Nat) := [(7549747200, 16777216), (7583301632, 268435456), (58265664, 64), (8589934592, 536870912), (9126805504, 67108864), (9193914368, 536870912), (9730785280, 268435456), (9999220736, 268435456)]

/-- The same, the last one first: as they stand in the list of what is done. -/
abbrev dE : List (Nat × Nat) := [(9999220736, 268435456), (9730785280, 268435456), (9193914368, 536870912), (9126805504, 67108864), (8589934592, 536870912), (58265664, 64), (7583301632, 268435456), (7549747200, 16777216)]

theorem areas_eq : restartAreas = aA ++ (aB ++ (aD ++ (aE ++ []))) := rfl

variable [XHost]

theorem zA_walk {j e : Nat} (hk : XInfixAt zA j) (he : j + zA.length = e) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) {l done : List (Nat × Nat)} {F : SepProp} (hok : ∀ p ∈ aA ++ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S (dA ++ done)) (anyAreas S l) F))) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S (aA ++ l)) F)) := by
  subst he
  simp only [aA, dA, List.cons_append, List.nil_append] at hok h ⊢
  iterate 8
    xrun hk
    refine area_call hz ?_ hal hstk hok ?_ ?_ (fun s hs hok => ?_)
    · exact ⟨hs.rsp, hs.saved, hs.df⟩
    · first
        | exact congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14)
        | exact (BitVec.add_comm _ _).trans (congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14))
    · rfl
  exact h _ hs hok

theorem zB_walk {j e : Nat} (hk : XInfixAt zB j) (he : j + zB.length = e) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hza : zaC.Meets 16 (Kraken.Labels.label! "cap_zero_again")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) {l done : List (Nat × Nat)} {F : SepProp} (hok : ∀ p ∈ aB ++ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S (dB ++ done)) (anyAreas S l) (memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ F)))) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S (aB ++ l)) (memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ F))) := by
  subst he
  simp only [aB, dB, List.cons_append, List.nil_append] at hok h ⊢
  xrun hk
  refine again_call hza ?_ hal hstk h14 hok ?_ ?_ (fun s hs hok => ?_)
  · exact ⟨hs.rsp, hs.saved, hs.df⟩
  · exact congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14)
  · rfl
  iterate 6
    xrun hk
    refine area_call hz ?_ hal hstk hok ?_ ?_ (fun s hs hok => ?_)
    · exact ⟨hs.rsp, hs.saved, hs.df⟩
    · first
        | exact congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14)
        | exact (BitVec.add_comm _ _).trans (congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14))
    · rfl
  exact h _ hs hok

theorem zD_walk {j e : Nat} (hk : XInfixAt zD j) (he : j + zD.length = e) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) {l done : List (Nat × Nat)} {F : SepProp} (hok : ∀ p ∈ aD ++ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S (dD ++ done)) (anyAreas S l) F))) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S (aD ++ l)) F)) := by
  subst he
  simp only [aD, dD, List.cons_append, List.nil_append] at hok h ⊢
  iterate 7
    xrun hk
    refine area_call hz ?_ hal hstk hok ?_ ?_ (fun s hs hok => ?_)
    · exact ⟨hs.rsp, hs.saved, hs.df⟩
    · first
        | exact congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14)
        | exact (BitVec.add_comm _ _).trans (congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14))
    · rfl
  exact h _ hs hok

theorem zE_walk {j e : Nat} (hk : XInfixAt zE j) (he : j + zE.length = e) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) {l done : List (Nat × Nat)} {F : SepProp} (hok : ∀ p ∈ aE ++ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S (dE ++ done)) (anyAreas S l) F))) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done) (anyAreas S (aE ++ l)) F)) := by
  subst he
  simp only [aE, dE, List.cons_append, List.nil_append] at hok h ⊢
  iterate 8
    xrun hk
    refine area_call hz ?_ hal hstk hok ?_ ?_ (fun s hs hok => ?_)
    · exact ⟨hs.rsp, hs.saved, hs.df⟩
    · first
        | exact congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14)
        | exact (BitVec.add_comm _ _).trans (congrArg (· + BitVec.ofNat 64 _) (hs.r14.trans h14))
    · rfl
  exact h _ hs hok

end ConLecheX86.F2.Again.Restart
