// 1800-2017 A.6.3: the "else" of an action_block is followed by a statement
// or a null statement. With a pass statement, the "else" binds to the
// assertion, not to the "if".
module main(input a);

  reg [7:0] x;

  always_comb begin
    x = 0;

    p0: assert(1) else;
    p1: assert(1) begin end else;

    if(a)
      p2: assert(1) else;
    else
      x = x + 1;

    // the "else" belongs to the assertion
    if(a)
      assert(1) begin end
      else x = 100;

    p3: assert(x == !a);
  end

  p4: assert property (@(posedge x[0]) 1) else;

endmodule
