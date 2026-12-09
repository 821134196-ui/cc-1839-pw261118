import UnitCert.Selftest

/-- `unitcert-test`: build-time/runtime acceptance suite as a standalone exe. -/
def main : IO UInt32 :=
  UnitCert.Selftest.runSelftest
