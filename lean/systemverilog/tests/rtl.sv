`timescale 1ns/1ps
package types_pkg;
  typedef enum logic [1:0] { IDLE, RUN = 2'd2, DONE } state_t;
  typedef struct packed {
    logic [3:0] tag;
    logic signed [11:0] data;
  } word_t;
  parameter int WIDTH = 16;
  function automatic logic [WIDTH-1:0] sat(input logic [WIDTH:0] x);
    return x[WIDTH] ? '1 : x[WIDTH-1:0];
  endfunction
endpackage

module counter import types_pkg::*; #(parameter N = 8, localparam M = N * 2)
  (input logic clk, rst_n,
   input word_t in,
   output logic [N-1:0] q,
   output state_t st);

  logic [M-1:0] wide;
  int unsigned cnt;
  word_t regs [0:3];
  wire [3:0] t = in.tag;

  assign wide = {q, q} ^ {M{1'b1}};

  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      q <= '0;
      st <= IDLE;
    end else begin
      q <= q + 1;
      unique case (st)
        IDLE: st <= RUN;
        RUN: if (q == '1) st <= DONE;
        default: st <= IDLE;
      endcase
    end

  always_comb begin
    cnt = 0;
    for (int i = 0; i < N; i++)
      cnt += q[i];
    regs[0] = '{tag: 4'h1, data: -12'sd5};
    regs[1] = '{default: '0};
  end

  genvar g;
  for (g = 0; g < 4; g = g + 1) begin : gen
    logic [g:0] v;
    assign v = in.data[g +: g + 1];
  end

  sub #(.W(N)) u_sub (.a(q), .y());
endmodule

module sub #(parameter W = 4) (input [W-1:0] a, output logic y);
  assign y = ^a && (a inside {[1:3], 7});
endmodule
