module main(input clk, input [7:0] b, input [1:0] i);

  // As select_after_blocking_assignment1.sv, for the argument of a
  // function and for a clocked block.
  function automatic logic select(logic [11:4] v, logic [1:0] k);
    return v[k + 4];
  endfunction

  wire r_function = select(b, i);

  logic [11:4] v;
  logic r_clocked, expected;
  initial r_clocked = 0;
  initial expected = 0;

  always @(posedge clk) begin
    v = b;
    r_clocked <= v[i + 4];
    expected <= b[i];
  end

  p0: assert property (@(posedge clk) r_function == b[i]);
  p1: assert property (@(posedge clk) r_clocked == expected);
  p2: assert property (@(posedge clk) r_function == b[i + 4]);

endmodule
