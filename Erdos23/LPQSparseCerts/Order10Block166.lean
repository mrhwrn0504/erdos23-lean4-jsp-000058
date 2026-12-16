module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11727,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3984_valid : lpqSparseCertificateCheck lpqOrder10Cert3984 = true := by
  decide +kernel

def lpqOrder10Cert3985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11732,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3985_valid : lpqSparseCertificateCheck lpqOrder10Cert3985 = true := by
  decide +kernel

def lpqOrder10Cert3986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11733,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3986_valid : lpqSparseCertificateCheck lpqOrder10Cert3986 = true := by
  decide +kernel

def lpqOrder10Cert3987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11734,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3987_valid : lpqSparseCertificateCheck lpqOrder10Cert3987 = true := by
  decide +kernel

def lpqOrder10Cert3988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11735,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3988_valid : lpqSparseCertificateCheck lpqOrder10Cert3988 = true := by
  decide +kernel

def lpqOrder10Cert3989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11736,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3989_valid : lpqSparseCertificateCheck lpqOrder10Cert3989 = true := by
  decide +kernel

def lpqOrder10Cert3990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11751,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3990_valid : lpqSparseCertificateCheck lpqOrder10Cert3990 = true := by
  decide +kernel

def lpqOrder10Cert3991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11753,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3991_valid : lpqSparseCertificateCheck lpqOrder10Cert3991 = true := by
  decide +kernel

def lpqOrder10Cert3992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11773,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3992_valid : lpqSparseCertificateCheck lpqOrder10Cert3992 = true := by
  decide +kernel

def lpqOrder10Cert3993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11791,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3993_valid : lpqSparseCertificateCheck lpqOrder10Cert3993 = true := by
  decide +kernel

def lpqOrder10Cert3994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11794,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3994_valid : lpqSparseCertificateCheck lpqOrder10Cert3994 = true := by
  decide +kernel

def lpqOrder10Cert3995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11796,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3995_valid : lpqSparseCertificateCheck lpqOrder10Cert3995 = true := by
  decide +kernel

def lpqOrder10Cert3996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11797,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3996_valid : lpqSparseCertificateCheck lpqOrder10Cert3996 = true := by
  decide +kernel

def lpqOrder10Cert3997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11826,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3997_valid : lpqSparseCertificateCheck lpqOrder10Cert3997 = true := by
  decide +kernel

def lpqOrder10Cert3998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11857,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3998_valid : lpqSparseCertificateCheck lpqOrder10Cert3998 = true := by
  decide +kernel

def lpqOrder10Cert3999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11884,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3999_valid : lpqSparseCertificateCheck lpqOrder10Cert3999 = true := by
  decide +kernel

def lpqOrder10Cert4000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11899,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4000_valid : lpqSparseCertificateCheck lpqOrder10Cert4000 = true := by
  decide +kernel

def lpqOrder10Cert4001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11901,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4001_valid : lpqSparseCertificateCheck lpqOrder10Cert4001 = true := by
  decide +kernel

def lpqOrder10Cert4002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11911,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4002_valid : lpqSparseCertificateCheck lpqOrder10Cert4002 = true := by
  decide +kernel

def lpqOrder10Cert4003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11912,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4003_valid : lpqSparseCertificateCheck lpqOrder10Cert4003 = true := by
  decide +kernel

def lpqOrder10Cert4004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11944,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4004_valid : lpqSparseCertificateCheck lpqOrder10Cert4004 = true := by
  decide +kernel

def lpqOrder10Cert4005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11965,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4005_valid : lpqSparseCertificateCheck lpqOrder10Cert4005 = true := by
  decide +kernel

def lpqOrder10Cert4006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11968,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4006_valid : lpqSparseCertificateCheck lpqOrder10Cert4006 = true := by
  decide +kernel

def lpqOrder10Cert4007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11969,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4007_valid : lpqSparseCertificateCheck lpqOrder10Cert4007 = true := by
  decide +kernel

end Erdos23
