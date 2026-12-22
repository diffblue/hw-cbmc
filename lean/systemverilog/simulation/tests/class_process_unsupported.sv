module m;
  process p;
  initial begin
    p = process::self();
    $display("%0d", p == null);
    $display("%s", p.status().name());
  end
endmodule
