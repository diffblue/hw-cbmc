// A conditional generate construct directly nested in an else branch
// (`else if`, no begin-end) is not a generate block of its own (27.5): its
// blocks belong to the outer construct, are numbered with its number
// (27.6), and their names are visible in the enclosing scope.
module sub(output logic s); assign s = 1'b1; endmodule
module gen_else_if #(parameter int K = 1) ();
  if (K == 0) begin initial $display("%m a"); end
  else if (K == 1) begin initial $display("%m b"); end
  else begin initial $display("%m c"); end
  if (1) begin initial $display("%m d"); end
  if (K == 0) begin : g_a
    sub u(.s());
  end else if (K == 1) begin : g_b
    sub u(.s());
  end
  if (K == 0) begin : h_a
    initial #1 $display("%b", g_a.u.s);
  end else if (K == 1) begin : h_b
    initial #1 $display("%m %b", g_b.u.s);
  end
endmodule
