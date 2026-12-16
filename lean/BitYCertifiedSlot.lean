module

public import BitYNumberProgram
public import BitYPrivateFastAdapter
public import BitYCertifiedScan

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitScreenArithmeticGate.walkInput :=
  BitYPrivate.fastWalkCode

theorem YPrograms.correct.BitScreenArithmeticGate.walkInput (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPrivate.FastWalkRel BitScreenArithmeticGate.walkInput
      YPrograms.code.BitScreenArithmeticGate.walkInput ρ :=
  BitYPrivate.fast_walk_rule ρ

#print axioms YPrograms.correct.BitScreenArithmeticGate.walkInput

noncomputable def YPrograms.code.BitPrivateNumberSchedule.top := BitYNumber.topCode

theorem YPrograms.correct.BitPrivateNumberSchedule.top (ρ : BitXCode.T) :
    BitXCode.Realizes BitYNumber.TopRule (@BitPrivateNumberSchedule.top) YPrograms.code.BitPrivateNumberSchedule.top ρ :=
  BitYNumber.top_rule ρ

#print axioms YPrograms.correct.BitPrivateNumberSchedule.top

noncomputable def YPrograms.code.BitPrivateNumberSchedule.schedule := BitYNumber.scheduleCode

theorem YPrograms.correct.BitPrivateNumberSchedule.schedule (ρ : BitXCode.T) :
    BitXCode.Realizes BitYNumber.ScheduleRule (@BitPrivateNumberSchedule.schedule) YPrograms.code.BitPrivateNumberSchedule.schedule ρ :=
  BitYNumber.schedule_rule ρ

#print axioms YPrograms.correct.BitPrivateNumberSchedule.schedule
