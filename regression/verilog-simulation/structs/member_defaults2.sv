// Default member values of unpacked structures (1800-2017 7.2.2):
// new elements of dynamic arrays, queues and associative arrays.
module main;
  typedef struct { int a = 1; int b; } t;
  typedef struct { t x; byte y[2] = '{3, 4}; } n_t;

  t dyn[], old[], assoc[int], nested[int][string];
  t queue[$];
  t fresh;
  n_t deep[int];

  initial begin
    dyn = new[2];
    $display("new %p", dyn);
    dyn[1].b = 5;
    old = dyn;
    dyn = new[3](old);
    $display("resized %p", dyn);

    queue.push_back(fresh);
    queue[0].b = 6;
    $display("queue %p", queue);

    // the write of a member allocates the element (7.8.6)
    assoc[4].b = 7;
    $display("assoc %p %0d", assoc[4], assoc.num());
    assoc[5].a++;
    $display("increment %p %0d", assoc[5], assoc.num());
    nested[1]["k"].b = 8;
    $display("nested %p", nested[1]["k"]);
    deep[2].y[1] = 9;
    $display("deep %p", deep[2]);
  end
endmodule
