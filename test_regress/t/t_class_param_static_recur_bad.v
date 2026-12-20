// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class C #(
    parameter int N = 1
);
  // At the recursion limit the qualifier has no specialization to link.
  static function int f();
    return C#(N + 1)::f();
  endfunction
endclass

module t;
  initial $display("%0d", C#(2)::f());
endmodule
