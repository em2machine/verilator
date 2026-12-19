// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2017 Josh Redford
// SPDX-License-Identifier: CC0-1.0

interface my_if #(
    parameter integer DW = 8
) ();
  logic valid;
  logic [DW-1:0] data;

  modport slave_mp(input valid, input data);

  modport master_mp(output valid, output data);

endinterface

interface plain_if #(
    int N = 4
);
  localparam int X = N * 3;
endinterface

module t (
    input wire clk,
    plain_if p,
    my_if.slave_mp in_if,
    my_if.master_mp out_if
);

  assign out_if.valid = in_if.valid;
  assign out_if.data = in_if.data;

  localparam int W = p.X;
  if (W != 12) $error("Wrong default interface parameter");
endmodule
