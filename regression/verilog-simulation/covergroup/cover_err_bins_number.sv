// Covergroups (19.5.1): the number of bins of b[N] is a positive
// integral expression; with an argument of the covergroup, it is checked
// when the covergroup is constructed (exit code 3, the message is in
// cover_err_bins_number.stderr).
module top;
  bit [1:0] a;
  covergroup cg (int n) with function sample();
    ca : coverpoint a { bins b[n] = {[0:3]}; }
  endgroup
  cg g2 = new(2);
  cg g0;
  initial begin
    $display("before");
    g0 = new(0);
    $display("not reached");
  end
endmodule
