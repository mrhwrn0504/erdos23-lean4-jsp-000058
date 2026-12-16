module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1519,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(6, 7), (6, 9)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0504_valid : lpqSparseCertificateCheck lpqOrder10Cert0504 = true := by
  decide +kernel

def lpqOrder10Cert0505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1524,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (4, 7), (5, 6)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (339, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0505_valid : lpqSparseCertificateCheck lpqOrder10Cert0505 = true := by
  decide +kernel

def lpqOrder10Cert0506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1531,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (7, 8), (8, 9)],
  demands := [(1, 6), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0506_valid : lpqSparseCertificateCheck lpqOrder10Cert0506 = true := by
  decide +kernel

def lpqOrder10Cert0507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1539,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0507_valid : lpqSparseCertificateCheck lpqOrder10Cert0507 = true := by
  decide +kernel

def lpqOrder10Cert0508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1540,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(197, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0508_valid : lpqSparseCertificateCheck lpqOrder10Cert0508 = true := by
  decide +kernel

def lpqOrder10Cert0509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1541,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(347, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0509_valid : lpqSparseCertificateCheck lpqOrder10Cert0509 = true := by
  decide +kernel

def lpqOrder10Cert0510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1542,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0510_valid : lpqSparseCertificateCheck lpqOrder10Cert0510 = true := by
  decide +kernel

def lpqOrder10Cert0511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1543,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(67, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0511_valid : lpqSparseCertificateCheck lpqOrder10Cert0511 = true := by
  decide +kernel

def lpqOrder10Cert0512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1544,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (477, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0512_valid : lpqSparseCertificateCheck lpqOrder10Cert0512 = true := by
  decide +kernel

def lpqOrder10Cert0513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1545,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0513_valid : lpqSparseCertificateCheck lpqOrder10Cert0513 = true := by
  decide +kernel

def lpqOrder10Cert0514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1546,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0514_valid : lpqSparseCertificateCheck lpqOrder10Cert0514 = true := by
  decide +kernel

def lpqOrder10Cert0515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1547,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0515_valid : lpqSparseCertificateCheck lpqOrder10Cert0515 = true := by
  decide +kernel

def lpqOrder10Cert0516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1548,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0516_valid : lpqSparseCertificateCheck lpqOrder10Cert0516 = true := by
  decide +kernel

def lpqOrder10Cert0517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1549,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0517_valid : lpqSparseCertificateCheck lpqOrder10Cert0517 = true := by
  decide +kernel

def lpqOrder10Cert0518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1568,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 2), (0, 9), (2, 3), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0518_valid : lpqSparseCertificateCheck lpqOrder10Cert0518 = true := by
  decide +kernel

def lpqOrder10Cert0519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1575,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 2), (2, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0519_valid : lpqSparseCertificateCheck lpqOrder10Cert0519 = true := by
  decide +kernel

def lpqOrder10Cert0520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1579,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0520_valid : lpqSparseCertificateCheck lpqOrder10Cert0520 = true := by
  decide +kernel

def lpqOrder10Cert0521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1588,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0521_valid : lpqSparseCertificateCheck lpqOrder10Cert0521 = true := by
  decide +kernel

def lpqOrder10Cert0522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1590,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0522_valid : lpqSparseCertificateCheck lpqOrder10Cert0522 = true := by
  decide +kernel

def lpqOrder10Cert0523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1591,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0523_valid : lpqSparseCertificateCheck lpqOrder10Cert0523 = true := by
  decide +kernel

def lpqOrder10Cert0524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1593,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0524_valid : lpqSparseCertificateCheck lpqOrder10Cert0524 = true := by
  decide +kernel

def lpqOrder10Cert0525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1595,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0525_valid : lpqSparseCertificateCheck lpqOrder10Cert0525 = true := by
  decide +kernel

def lpqOrder10Cert0526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1601,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 8), (1, 6), (2, 6), (3, 6), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0526_valid : lpqSparseCertificateCheck lpqOrder10Cert0526 = true := by
  decide +kernel

def lpqOrder10Cert0527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1604,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0527_valid : lpqSparseCertificateCheck lpqOrder10Cert0527 = true := by
  decide +kernel

end Erdos23
