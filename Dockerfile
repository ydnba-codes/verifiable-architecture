# Release container for the standalone CLI. Build with:
#   docker build -t architecture-check .
FROM ubuntu:24.04 AS build

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    bash ca-certificates curl git python3 \
    && rm -rf /var/lib/apt/lists/*

# Pinned elan v4.1.2 release asset + checksum.
RUN curl -fsSL https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz \
    && echo "f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b  /tmp/elan.tar.gz" | sha256sum -c - \
    && mkdir -p /tmp/elan-install && tar -xzf /tmp/elan.tar.gz -C /tmp/elan-install \
    && /tmp/elan-install/elan-init -y --default-toolchain none --no-modify-path

ENV PATH="/root/.elan/bin:${PATH}"
WORKDIR /src
COPY architecture-lean ./architecture-lean
RUN cd architecture-lean && lake build architecture-check

FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /src/architecture-lean/.lake/build/bin/architecture-check /usr/local/bin/architecture-check
ENTRYPOINT ["architecture-check"]
