// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module leaf #(
    parameter int W = 1
);
  logic [W-1:0] data;
endmodule

module t;
  // Neither instance has a width until the other has been specialized.
  leaf #(.W($bits(b.data))) a ();
  leaf #(.W($bits(a.data))) b ();
endmodule
