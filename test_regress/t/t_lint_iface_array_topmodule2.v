// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2017 Josh Redford
// SPDX-License-Identifier: CC0-1.0

interface my_if #(
    parameter DW = 8
) ();

  logic valid;
  logic [DW-1:0] data;

  modport slave_mp(input valid, input data);

  modport master_mp(output valid, output data);

endinterface

interface plain_if #(
    int N = 5
);
  logic [N-1:0] data;
endinterface

module t (
    input wire clk,
    plain_if p[2],
    my_if.slave_mp in_if[2],
    my_if.master_mp out_if[2]
);

  if ($bits(p[1].data) != 5) $error("Wrong interface element width");

  assign out_if[0].valid = in_if[0].valid;
  assign out_if[0].data = in_if[0].data;

  assign out_if[1].valid = in_if[1].valid;
  assign out_if[1].data = in_if[1].data;

endmodule
