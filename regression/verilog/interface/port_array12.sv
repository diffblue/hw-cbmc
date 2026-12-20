// Arrays of interface ports (IEEE 1800-2017 25.4)
interface myInterface;
  int i;
endinterface

module sub(myInterface bus[0:3]);
  initial assert(bus[0].i == 30);
  initial assert(bus[1].i == 20);
  initial assert(bus[2].i == 30);
  initial assert(bus[3].i == 20);
  initial assert(bus[3].i == 30);
endmodule

module main;
  myInterface a(), b();

  initial begin
    a.i = 30;
    b.i = 20;
  end

  // 1800-2017 10.9.1: replication in an assignment pattern
  sub sub_inst('{2{a, b}});
endmodule
