// Covergroups embedded in classes (19.4): each object has an instance
// that samples the properties of the object.
class Packet;
  bit [1:0] kind;
  bit [3:0] len;
  static int count;

  // sampled by sample()
  covergroup cov;
    ck : coverpoint kind;
    cl : coverpoint len { bins short_ = {[0:7]}; bins long_ = {[8:15]}; }
    kl : cross ck, cl;
  endgroup

  // with an argument, sampled when len changes
  covergroup lens (int lim) @(len);
    coverpoint len { bins lo = {[0:lim]}; bins hi = {[lim+1:$]}; }
  endgroup

  function new(int lim);
    cov = new;
    lens = new(lim);
    count++;
  endfunction

  function void set(bit [1:0] k, bit [3:0] l);
    kind = k;
    len = l;
    cov.sample();
  endfunction
endclass

module top;
  Packet p, q;
  int cov, tot;
  real r;

  task show(string what, Packet x);
    r = x.cov.get_inst_coverage(cov, tot);
    $display("%s: cov %0.2f%% (%0d/%0d), ck %0.0f, cl %0.0f, kl %0.2f, lens %0.0f", what, r, cov, tot,
             x.cov.ck.get_inst_coverage(), x.cov.cl.get_inst_coverage(),
             x.cov.kl.get_inst_coverage(), x.lens.get_inst_coverage());
  endtask

  initial begin
    p = new(3);     // lens of p: lo = {0..3}, hi = {4..15}
    q = new(9);     // lens of q: lo = {0..9}, hi = {10..15}
    p.set(0, 1);    // p: kind 0, short_
    #1;
    p.set(1, 9);    // p: kind 1, long_
    #1;
    q.set(3, 9);    // q: kind 3, long_
    #1;
    // p: ck 2/4, cl 2/2, kl <auto[0],short_> <auto[1],long_> 2/8:
    //    (50 + 100 + 25)/3 = 58.33 (6/14); lens of p: len 1 (lo), 9 (hi): 100
    show("p", p);
    // q: ck 1/4, cl 1/2, kl 1/8: (25 + 50 + 12.5)/3 = 29.17 (3/14);
    //    lens of q: len 9 (lo): 50
    show("q", q);
    // the type: the average of the two instances, (58.33 + 29.17)/2 = 43.75
    $display("type: %0.2f%%", p.cov.get_coverage());
    $display("objects: %0d", Packet::count);
  end
endmodule
