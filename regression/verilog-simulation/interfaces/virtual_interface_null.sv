// The members of a null virtual interface are a fatal run-time error (25.9)
interface sig_if;
  logic a;
endinterface

module main;
  virtual sig_if v;
  initial begin
    if(v == null) $display("null");
    v.a = 1;
    $display("not reached");
  end
endmodule
