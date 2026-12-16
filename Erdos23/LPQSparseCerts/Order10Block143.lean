module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10048,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(166, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3432_valid : lpqSparseCertificateCheck lpqOrder10Cert3432 = true := by
  decide +kernel

def lpqOrder10Cert3433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10049,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(294, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3433_valid : lpqSparseCertificateCheck lpqOrder10Cert3433 = true := by
  decide +kernel

def lpqOrder10Cert3434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10050,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3434_valid : lpqSparseCertificateCheck lpqOrder10Cert3434 = true := by
  decide +kernel

def lpqOrder10Cert3435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10056,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3435_valid : lpqSparseCertificateCheck lpqOrder10Cert3435 = true := by
  decide +kernel

def lpqOrder10Cert3436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10057,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3436_valid : lpqSparseCertificateCheck lpqOrder10Cert3436 = true := by
  decide +kernel

def lpqOrder10Cert3437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10058,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3437_valid : lpqSparseCertificateCheck lpqOrder10Cert3437 = true := by
  decide +kernel

def lpqOrder10Cert3438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10060,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3438_valid : lpqSparseCertificateCheck lpqOrder10Cert3438 = true := by
  decide +kernel

def lpqOrder10Cert3439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10070,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3439_valid : lpqSparseCertificateCheck lpqOrder10Cert3439 = true := by
  decide +kernel

def lpqOrder10Cert3440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10071,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3440_valid : lpqSparseCertificateCheck lpqOrder10Cert3440 = true := by
  decide +kernel

def lpqOrder10Cert3441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10073,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3441_valid : lpqSparseCertificateCheck lpqOrder10Cert3441 = true := by
  decide +kernel

def lpqOrder10Cert3442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10074,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3442_valid : lpqSparseCertificateCheck lpqOrder10Cert3442 = true := by
  decide +kernel

def lpqOrder10Cert3443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10075,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3443_valid : lpqSparseCertificateCheck lpqOrder10Cert3443 = true := by
  decide +kernel

def lpqOrder10Cert3444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10076,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3444_valid : lpqSparseCertificateCheck lpqOrder10Cert3444 = true := by
  decide +kernel

def lpqOrder10Cert3445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10077,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3445_valid : lpqSparseCertificateCheck lpqOrder10Cert3445 = true := by
  decide +kernel

def lpqOrder10Cert3446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10080,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(1, 4), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3446_valid : lpqSparseCertificateCheck lpqOrder10Cert3446 = true := by
  decide +kernel

def lpqOrder10Cert3447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10081,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3447_valid : lpqSparseCertificateCheck lpqOrder10Cert3447 = true := by
  decide +kernel

def lpqOrder10Cert3448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10082,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3448_valid : lpqSparseCertificateCheck lpqOrder10Cert3448 = true := by
  decide +kernel

def lpqOrder10Cert3449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10083,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3449_valid : lpqSparseCertificateCheck lpqOrder10Cert3449 = true := by
  decide +kernel

def lpqOrder10Cert3450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10084,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3450_valid : lpqSparseCertificateCheck lpqOrder10Cert3450 = true := by
  decide +kernel

def lpqOrder10Cert3451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10085,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3451_valid : lpqSparseCertificateCheck lpqOrder10Cert3451 = true := by
  decide +kernel

def lpqOrder10Cert3452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10086,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3452_valid : lpqSparseCertificateCheck lpqOrder10Cert3452 = true := by
  decide +kernel

def lpqOrder10Cert3453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10087,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3453_valid : lpqSparseCertificateCheck lpqOrder10Cert3453 = true := by
  decide +kernel

def lpqOrder10Cert3454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10094,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3454_valid : lpqSparseCertificateCheck lpqOrder10Cert3454 = true := by
  decide +kernel

def lpqOrder10Cert3455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10095,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3455_valid : lpqSparseCertificateCheck lpqOrder10Cert3455 = true := by
  decide +kernel

end Erdos23
