// A process cannot wait for its own end (1800-2017 9.7)
module main;
  process p;
  initial begin
    p = process::self();
    p.await();
  end
endmodule
