-- IEEE 1076-2008 3.3.1: the entity name of an architecture body shall
-- denote an entity declaration of the same library; there is none.
entity architecture_of_unknown_entity is
end;
architecture rtl of architecture_of_unknown_entity is
begin
end;
architecture rtl of nonexistent is -- illegal: no entity nonexistent
begin
end;
