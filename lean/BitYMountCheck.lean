module

public import BitYCertifiedScreen
public import BitYMountCode

@[expose] public section

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

theorem BitYMount.installed :
    YPrograms.code.BitPrivatePaidScreen.mount = BitYMount.program BitYSource.singleBody := rfl
#print axioms BitYMount.installed
