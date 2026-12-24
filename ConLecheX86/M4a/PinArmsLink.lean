module

public import ConLecheX86.M4a.PinArms
public import ConLecheX86.M4a.NatPinsLink
public import ConLecheX86.M4a.ByteOpsLink
public import ConLecheX86.M4a.ColdLink
public import ConLecheX86.M4a.StrGateLink
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem natPinsGrows_kept {st st' : Store} (g : NatPins.Grows st st') :
    st.WF → Kept.Grows st st' := by
  induction g with
  | refl => intro _; exact Kept.Grows.refl _
  | step hk hi _ ih =>
    intro hwf
    exact (Kept.intern_grows hwf hk hi).trans (ih ((NatPins.Grows.single hk hi).wf_ext hwf).1)

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

theorem armEnv_of_coreSpec (hC : CoreSpec C KOK) (P : Env) : NatPins.ArmEnv C (NatPins.KOKd KOK P) where
  defeq := fun hk ha hb hsa hsb hr => by
    obtain ⟨k', x, r⟩ := hC.defeq hk.2 hk.1 ha hb hsa hsb hr
    exact ⟨⟨k', hk.2⟩, x, r⟩
  infer := fun hk hh hs hr => by
    obtain ⟨k', x, r⟩ := hC.infer hk.2 hk.1 hh hs hr
    exact ⟨⟨k', hk.2⟩, x, r⟩
  wf := fun hk => hC.wf hk.1
  ctx := fun hk => hC.ctx hk.1
  envOK := fun hk => hC.view hk.1
  store_with := hC.store_with
  grow := fun hk g hwf' => ⟨hC.grow hk.1 (natPinsGrows_kept g (hC.wf hk.1)) hwf', hk.2⟩
  growK := fun hk g hwf' => ⟨hC.grow hk.1 g hwf', hk.2⟩

/-- **LINK: the pinned arms.** -/
theorem thePinArms_spec (hC : CoreSpec C KOK) : PinArmsSpec C KOK (thePinArms C) where
  natOpArmH := fun hP hk hci hn hf hrun =>
    natOpArmH_pa (armEnv_of_coreSpec hC _) hP hk hci hn hf hrun
  byteOpArmH := fun hP hk hci hn hf hrun => by
    obtain ⟨hk', hx, hp⟩ := byteOpArmH_link (armEnv_of_coreSpec hC _) (env := _) ⟨hk, hP⟩ hci
      (decCI_name hci) (List.contains_iff_mem.mp hn) hf hrun
    exact ⟨hk'.1, hx, hp⟩
  divModPinH := fun hP hk hin hci hn hf hr hp hrun =>
    checkDivModPinH_pa (armEnv_of_coreSpec hC _) hP hk hin hci hn hf hr hp hrun
  ofListGateH := fun hP hk hin hci hn hf hr hp hrun =>
    ofListGateH_pa (armEnv_of_coreSpec hC _) hP hk hin hci hn hf hr hp hrun
  reducePinH := fun hP hk hci hx hn hf hrun =>
    checkReducePinH_pa (armEnv_of_coreSpec hC _) hP hk hci hx hn hf hrun
  strGateBeforeH := fun hP hk hin hd hp hrun =>
    strGateBeforeH_pa (armEnv_of_coreSpec hC _) hP hk hin hd hp hrun

/-- **LINK: the cold checks with the pinned arms chosen**: from `CoreSpec` alone. -/
theorem theColdP_spec (hC : CoreSpec C KOK) : ColdSpec C KOK (theCold C (thePinArms C)) :=
  theCold_spec' C KOK (thePinArms C) (thePinArms_spec hC)

end ConLecheX86.Link
