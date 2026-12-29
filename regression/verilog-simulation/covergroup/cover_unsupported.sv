// Covergroups: a construct beyond an implementation limit is reported
// as unsupported when the covergroup is constructed (exit code 3; the
// message is in cover_unsupported.stderr): here, a 'with' expression on
// the 2^32 values of a coverpoint (19.5.1.1).
module top;
  int a;
  covergroup cg with function sample();
    ca : coverpoint a {
      bins pos = ca with (item > 0);
    }
  endgroup
  cg g;
  initial begin
    $display("before");
    g = new;
    $display("not reached");
  end
endmodule
